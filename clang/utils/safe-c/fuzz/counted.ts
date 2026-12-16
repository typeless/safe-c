// Random counted-buffer subscripts for a differential test of the core
// prover's mul rule against the old prover: element, count and index types,
// guards and offsets vary, and a `compare gained` line is a finding.
// usage: bun counted.ts <seed> <functions> <out.c>
const seed = Number(process.argv[2] ?? 1);
const count = Number(process.argv[3] ?? 50);
const out = process.argv[4] ?? "counted.c";
let st = (Math.imul(seed, 2654435761 | 0) + 1) & 0x7fffffff;
function rnd(n: number): number {
  st = (Math.imul(st, 1103515245) + 12345) & 0x7fffffff;
  return Math.floor((st / 0x80000000) * n);
}
const pick = <T>(xs: T[]): T => xs[rnd(xs.length)];
const elems = ["char", "short", "int", "long", "struct three", "struct twelve"];
const counts = ["int", "unsigned", "long", "size_t", "unsigned char", "short", "unsigned long long"];
const indices = ["int", "unsigned", "long", "size_t", "unsigned char", "long long"];
function guard(i: string, n: string): string {
  const c = pick(["0", "1", "2", "3", "4"]);
  return pick([
    `${i} < ${n}`, `${i} <= ${n}`, `${i} < ${n} - ${c}`, `${i} + ${c} < ${n}`,
    `${i} >= 0 && ${i} < ${n}`, `${i} >= 0 && ${i} <= ${n}`, `${n} > ${c}`,
    `${i} < ${n} && ${n} > ${c}`, `${i} * 2 < ${n}`, `${i} < ${n} / 2`,
    `${i} - 1 < ${n}`, `(size_t)${i} < (size_t)${n}`, `${i} != ${n}`,
  ]);
}
function index(i: string): string {
  const c = pick(["1", "2", "3"]);
  return pick([i, i, `${i} + ${c}`, `${i} - ${c}`, c, "0", `${i} * 2`, `${i} / 2`]);
}
const lines = [
  "typedef __SIZE_TYPE__ size_t;",
  "struct three { char a[3]; };",
  "struct twelve { int a[3]; };",
];
for (let k = 0; k < count; k++) {
  const e = pick(elems), ct = pick(counts), it = pick(indices);
  const attr = pick(["__counted_by", "__counted_by", "__sized_by"]);
  const access = e.startsWith("struct")
    ? `${e} *q = &p[${index("i")}]; (void)q->a[0];`
    : `${e} v = p[${index("i")}]; (void)v;`;
  if (rnd(10) < 3)
    lines.push(`int f${k}(${e} *${attr}(n) p, ${ct} n) { for (${it} i = 0; ${guard("i", "n")}; i++) { ${access} } return 1; }`);
  else
    lines.push(`int f${k}(${e} *${attr}(n) p, ${ct} n, ${it} i) { if (${guard("i", "n")}) { ${access} return 1; } return 0; }`);
}
await Bun.write(out, lines.join("\n") + "\n");
