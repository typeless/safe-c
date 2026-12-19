#!/bin/bash
R=$(cd "$(dirname "$0")" && pwd); F=$(cd "$R/../.." && pwd); C=${CLANG:-$F/build.noindex/bin/clang}; SDK=$(xcrun --show-sdk-path)
[ -x "$C" ] || { echo "compare-census: no compiler at $C" >&2; exit 1; }
O=$(mktemp -d); N=$(sysctl -n hw.ncpu)
export C F O
python3 - "$F" "$O" "$SDK" "$R/compare-census-tus.txt" "$("$C" -print-resource-dir)" >"$O/jobs" <<'PY' || exit 1
import glob, os, re, shlex, subprocess, sys
F, O, SDK, TUS, RES = sys.argv[1:]
H = F + '/clang/utils/safe-c/holes'
SRC = O + '/src'
def job(group, name, args):
    print('\t'.join([group, name] + args))
def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, 'w').write(text)
def bundles(path):
    parts = re.split(r'^//// ', open(path).read(), flags=re.M)[1:]
    return [(p[:p.index('\n')], p[p.index('\n') + 1:]) for p in parts]
for f in sorted(glob.glob(F + '/clang/test/Sema/safe-c-*.c')):
    if '/safe-c-core-' in f:
        continue
    lines = open(f).read().splitlines()
    cmd, cur = None, ''
    for l in lines:
        m = re.search(r'RUN:(.*)$', l)
        if not m:
            continue
        part = m.group(1).rstrip()
        if part.endswith('\\'):
            cur += part[:-1] + ' '
            continue
        cur += part
        if '%clang_cc1' in cur and 'not ' not in cur.split('%clang_cc1')[0]:
            cmd = cur
            break
        cur = ''
    if not cmd:
        continue
    t = SRC + '/lit/t-' + os.path.basename(f)
    if any(re.search(r'RUN:.*split-file', l) for l in lines):
        os.makedirs(t, exist_ok=True)
        subprocess.run([F + '/build.noindex/bin/split-file', f, t], check=True)
    cmd = cmd.split('|')[0].split('%clang_cc1', 1)[1]
    cmd = cmd.replace('%s', f).replace('%S', os.path.dirname(f)).replace('%t', t)
    args = [a for a in shlex.split(cmd) if not a.startswith('-verify') and a != '-o' and a != '-fsafe-c-bounds=runtime']
    job('lit', os.path.basename(f), ['-cc1', '-internal-isystem', RES + '/include', '-nostdsysteminc'] + args)
driver = ['-fsafe-c', '-isysroot', SDK, '-w', '-fsyntax-only', '-ferror-limit=0', '-fno-crash-diagnostics']
for l in open(TUS):
    label, f, flags = l.rstrip('\n').split('|')
    job('ports', label + ':' + f, driver + flags.split() + [f])
old_marks = ['-D_Taken_if_true=', '-D_Taken_if_zero=', '-D_Exclusive=', '-D_View=', '-D_Unchecked=', '-D_Returns_owned=',
             '-D_Lifetimebound=', '-D_Unsynchronized=', '-D_Takes(N)=', '-D_Drop(f)=__attribute__((cleanup(f)))']
std = ['-I', F + '/safe-c-std']
pre = open(H + '/pre.h').read()
for x in 'abc':
    for name, body in bundles(f'{H}/{x}.txt'):
        p = f'{SRC}/holes/{x}/{name}.c'
        write(p, pre + body)
        job('holes', f'{x}.txt:{name}', driver + old_marks + std + [p])
singles = [H + '/dfree.c'] + [f for d in ['void', 'frees', 'juliet', 'tags', 'round6', 'round7', 'round8', 'round9',
                                          'round10', 'round11', 'round12', 'audit'] for f in sorted(glob.glob(f'{H}/{d}/*.c'))]
for f in singles:
    job('holes', os.path.relpath(f, H), driver + old_marks + std + [f])
for f in sorted(glob.glob(H + '/blind2/p/*.c')):
    job('holes', os.path.relpath(f, H), driver + std + [f])
for f in sorted(glob.glob(H + '/link/*/*.c')):
    job('holes', os.path.relpath(f, H), driver + std + ['-I', H + '/link/common', f])
corpus = F + '/clang/utils/safe-c/corpus'
for b in sorted(glob.glob(corpus + '/*.txt')):
    if os.path.basename(b) in ('verdicts.txt', 'accepted.txt', 'libc-accepted.txt', 'refused.txt'):
        continue
    for name, body in bundles(b):
        rel = os.path.basename(b)[:-4] + '/' + name
        p = f'{SRC}/corpus/{rel}'
        write(p, body)
        job('corpus', rel, driver + std + [p])
PY
for own in false true; do
  mkdir -p "$O/$own"
  awk '{print NR "\t" $0}' "$O/jobs" | tr '\n' '\0' | xargs -0 -n1 -P "$N" bash -c '
    IFS=$'"'"'\t'"'"' read -ra a <<<"$1"
    cd "$F" && "$C" "${a[@]:3}" -mllvm -safe-c-ownership='"$own"' -mllvm -safe-c-core-compare=true >"$O/'"$own"'/${a[0]}.out" 2>&1 </dev/null
    printf "%s\t%s\t%s\t%s\n" "${a[0]}" "${a[1]}" "${a[2]}" "$?"' _ >"$O/$own.status"
done
python3 - "$O" "$F" <<'PY'
import collections, os, re, sys
O, F = sys.argv[1:]
kinds = ['subscript', 'deref', 'member', 'to-single', 'to-indexable', 'indexable-arith', 'bounds-check', 'flex-count', 'ctype',
         'term-step', 'term-assign', 'term-from-indexable', 'pre', 'post', 'inv-write', 'inv-init', 'loop-inv']
groups = ['lit', 'ports', 'holes', 'corpus']
def norm(s):
    return s.replace(O + '/src/', '').replace(F + '/', '')
print('outputs in', O)
for own in ['false', 'true']:
    lost = collections.defaultdict(collections.Counter)
    other, kinds_lines, crashes, ran = [], [], [], collections.Counter()
    for line in open(f'{O}/{own}.status'):
        i, group, name, rc = line.rstrip('\n').split('\t')
        ran[group] += 1
        text = open(f'{O}/{own}/{i}.out', errors='replace').read()
        if int(rc) >= 128 or re.search(r'PLEASE submit|Assertion .* failed|UNREACHABLE|frontend command failed due to signal', text):
            crashes.append(f'{group} {name} rc={rc}')
        for l in text.splitlines():
            f = l.split()
            if f[:1] != ['compare'] or len(f) < 3:
                continue
            if f[1] == 'lost':
                lost[group][f[2]] += 1
            elif f[1] == 'kinds':
                kinds_lines.append((group, name, norm(l)))
            else:
                other.append((group, f[1], f[2], f'{group} {name}: {norm(l)}'))
    print(f'\n== ownership={own}: lost keys by kind ==')
    print('| kind | ' + ' | '.join(groups) + ' |')
    print('|---' * (len(groups) + 1) + '|')
    for k in kinds + sorted({k for g in groups for k in lost[g]} - set(kinds)):
        print(f'| {k} | ' + ' | '.join(str(lost[g][k]) for g in groups) + ' |')
    print('| total | ' + ' | '.join(str(sum(lost[g].values())) for g in groups) + ' |')
    print('| TUs run | ' + ' | '.join(str(ran[g]) for g in groups) + ' |')
    print(f'\n== ownership={own}: keys that are not lost: {len(other)} ==')
    for (group, difference, kind), c in sorted(collections.Counter(o[:3] for o in other).items()):
        print(f'  {group} {difference} {kind}: {c}')
    print('\n'.join(o[3] for o in other))
    print(f'\n== ownership={own}: crashes: {len(crashes)} ==')
    print('\n'.join(crashes))
    missing = []
    for group, name, l in kinds_lines:
        m = re.search(r" old=(\S+) new=(\S+)$", l)
        old = collections.Counter(k for k in m.group(1).split(',') if k != '-')
        new = collections.Counter(k for k in m.group(2).split(',') if k != '-')
        if set(old) - set(new):
            missing.append(f'{group} {name}: {l}')
    print(f'\n== ownership={own}: kinds lines: {len(kinds_lines)}; where the core lacks a kind the old prover has: {len(missing)} ==')
    print('\n'.join(missing))
PY
