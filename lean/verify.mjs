import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync, writeFileSync, mkdtempSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const [root, ...args] = process.argv.slice(2);
if (!root || !existsSync(path.resolve(root, 'UPSTREAM/dependencies.json'))) {
  throw Error('Usage: node verify.mjs /path/to/OAI-FLT-with-Mathlib [--built] [--list] [File.lean ...]');
}
const cwd = path.resolve(root);
const env = {...process.env, LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '1',
  MATHLIB_NO_CACHE_ON_UPDATE: '1'};
const names = args.filter(a => a.endsWith('.lean'));
const requested = names.length ? names : ['Recovery87.lean', 'OAIBridge87.lean',
  'Scales215.lean', 'Terminal215.lean', 'WireRules215.lean', 'Density215.lean',
  'Products215.lean', 'Witness215.lean', 'SharedProduct215.lean', 'Trivial215.lean',
  'Fourier215.lean', 'ThreeTerms215.lean', 'History215.lean', 'Full215.lean',
  'PairNet215.lean', 'RectangleLimit215.lean', 'TerminalOrder215.lean', 'PolynomialRear215.lean',
  'SquareTail215.lean', 'LedgerReadings215.lean', 'LedgerLab215.lean',
  'LedgerFrames215.lean', 'LedgerWitness215.lean', 'PlanPassage215.lean',
  'PrimeWindow215.lean'];
const hash = b => createHash('sha256').update(b).digest('hex');
const files = new Map();
const deps = new Set();
function visit(name) {
  if (files.has(name)) return;
  if (!/^\w+\.lean$/.test(name)) throw Error(`Unexpected file name ${name}`);
  const src = readFileSync(path.join(here, name), 'utf8');
  for (const [,mod] of src.matchAll(/^(?:public )?import (?:all )?([\w.]+)/gm)) {
    if (/^(Std|Lean|Init)(\.|$)/.test(mod)) continue;
    if (mod.startsWith('OAI.') || mod.startsWith('Mathlib.')) deps.add(mod);
    else visit(mod + '.lean');
  }
  const targets = [...src.matchAll(/^#print axioms (\S+)/gm)].map(m => m[1]);
  if (!targets.length) throw Error(`No axiom queries in ${name}`);
  files.set(name, {hash: hash(src), targets});
}
for (const name of requested) visit(name);
if (args.includes('--list')) {
  console.log(JSON.stringify({local: [...files.keys()], external: [...deps]}, null, 2));
  process.exit(0);
}
const out = mkdtempSync(path.join(tmpdir(), 'flt-verify-'));
const depsJSON = readFileSync(path.join(cwd, 'UPSTREAM/dependencies.json'), 'utf8');
const vendor = JSON.parse(depsJSON).map(d => path.join(cwd, 'vendor', d.name));
const run = (exe, argv, stdio='pipe') => {
  const res = spawnSync(exe, argv, {cwd, env, stdio, encoding:'utf8', maxBuffer:64*1024*1024});
  if (res.error) throw res.error;
  return res;
};
console.log('Results:', out);
const lean = run('lean', ['--version']);
if (lean.status !== 0 || !lean.stdout.includes('version 4.34.1,')) {
  throw Error(`Expected Lean 4.34.1. ${lean.stdout} ${lean.stderr}`);
}
console.log(lean.stdout.trim());
if (!args.includes('--built')) {
  const build = run('lake', ['build', ...[...deps].map(m => `+${m}:olean`)], 'inherit');
  if (build.status !== 0) process.exit(build.status ?? 1);
}
env.LEAN_PATH = [out,...[cwd,...vendor].map(p=>path.join(p,'.lake','build','lib','lean'))].join(path.delimiter);
const audit = {toolchain:lean.stdout.trim(), dependencies:hash(depsJSON),
  upstreamIndex:hash(readFileSync(path.join(cwd,'UPSTREAM/GIT-BLOBS.tsv'))), modules:[]};
for (const [name, spec] of files) {
  const file = path.join(here,name);
  const obj = path.join(out, name.replace(/\.lean$/, '.olean'));
  console.log('Checking', name);
  const r = run('lean', ['-DautoImplicit=false','-R',here,'-o',obj,file]);
  const log = (r.stdout || '') + (r.stderr || '');
  writeFileSync(path.join(out, name+'.log'), log);
  console.log(log.trim());
  const reports = [...log.matchAll(/'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/g)]
    .map(m => ({theorem:m[1], axioms:m[2] ? m[2].split(/,\s*/) : []}));
  const unknown = reports.flatMap(m => m.axioms).filter(a =>
    !['propext','Quot.sound','Classical.choice'].includes(a));
  const ok = r.status === 0 && existsSync(obj) && !/sorryAx|declaration uses .sorry./.test(log) &&
    reports.length === spec.targets.length && reports.every((m,i) => m.theorem === spec.targets[i]) &&
    unknown.length === 0 && hash(readFileSync(file)) === spec.hash;
  audit.modules.push({name, ...spec, exit: r.status, signal: r.signal, reports, unknown, ok});
  writeFileSync(path.join(out,'audit.json'), JSON.stringify(audit, null, 2)+'\n');
  if (!ok) throw Error(`Failed ${name}, see ${out}/audit.json`);
}
console.log(`Verified ${files.size} modules. Logs: ${out}`);
