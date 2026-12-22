#!/bin/bash
if [ $# -ne 2 ]; then
  echo "usage: compare-census.sh OLD_CLANG NEW_CLANG" >&2
  exit 1
fi
R=$(cd "$(dirname "$0")" && pwd); F=$(cd "$R/../.." && pwd); C=$1; SDK=$(xcrun --show-sdk-path)
for X in "$1" "$2"; do
  [ -x "$X" ] || { echo "compare-census: no compiler at $X" >&2; exit 1; }
done
O=$(mktemp -d)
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
python3 - "$O" "$F" "$1" "$2" <<'PY'
import collections, concurrent.futures, os, re, subprocess, sys
O, F, OLD, NEW = sys.argv[1:]
MESSAGE = re.compile(r': (error|note|warning|fatal error): |Stack dump|Assertion ')
jobs = [line.rstrip('\n').split('\t') for line in open(O + '/jobs')]

def messages(clang, args, own):
    ran = subprocess.run([clang] + args + ['-mllvm', '-safe-c-ownership=' + own], cwd=F, capture_output=True,
                         text=True, errors='replace', stdin=subprocess.DEVNULL)
    return ran.returncode, collections.Counter(l for l in ran.stderr.split('\n') if MESSAGE.search(l))

def compared(job, own):
    return messages(OLD, job[2:], own), messages(NEW, job[2:], own)

for own in ['false', 'true']:
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool, open(f'{O}/{own}.txt', 'w') as out:
        for (group, name, *_), (old, new) in zip(jobs, pool.map(lambda job: compared(job, own), jobs)):
            counts['same' if old == new else 'newly rejected' if old[0] == 0 != new[0] else
                   'newly accepted' if old[0] != 0 == new[0] else 'other messages'] += 1
            if new[0] not in (0, 1):
                counts['crash'] += 1
            if old != new:
                print('##', group, name, old[0], new[0], file=out)
                for mark, only in ('-', old[1] - new[1]), ('+', new[1] - old[1]):
                    for line in only.elements():
                        print(mark, line, file=out)
    print(f'ownership={own}:', ', '.join(f'{k} {n}' for k, n in sorted(counts.items())), f'({O}/{own}.txt)')
PY
