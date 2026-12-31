"""Repeats all the checks of the paper (about two minutes).             python3 run_all.py [--search]
Requires python-flint, sympy and a C++ compiler (g++).  With --search the 59 finite rules are also computed again with the
program families and compared with the files in rules/ (some more seconds)."""
import os, subprocess, sys, tempfile, time
D = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.mkdtemp(); bad = []
def run(name, cmd, env=None):
    t = time.time(); r = subprocess.run(cmd, cwd=D, capture_output=True, text=True, env=env); L = [l for l in r.stdout.strip().split('\n') if l]
    ok = r.returncode == 0 and 'FAIL' not in r.stdout; print('%-24s %-5s %5.0fs   %s' % (name, 'ok' if ok else 'ERROR', time.time() - t, L[-1] if L else r.stderr.strip()[-200:]), flush=True)
    if not ok: bad.append(name)
def compile(name): subprocess.run(['g++', '-O2', '-std=c++17', '-o', os.path.join(tmp, name), os.path.join(D, name + '.cpp')], check=True); return os.path.join(tmp, name)
for f in ('check_formulas', 'check_rules', 'solve_rules', 'hand_rules', 'check_systems', 'degrees'): run(f + '.py', [sys.executable, f + '.py'])
run('recurrences.cpp', [compile('recurrences')])
if '--search' in sys.argv:
    exe = compile('families'); diff = []; t = time.time(); L = sorted(os.listdir(os.path.join(D, 'rules')))
    for f in L:
        P = f[:-4].split('_'); e = dict(os.environ)
        if tuple(P) in (('1234', '1243'), ('1234', '1324'), ('1234', '2143'), ('1243', '1324'), ('1243', '2134')): e['NODES'] = '1'
        o = subprocess.run([exe, '1', '2', '500', *P], capture_output=True, text=True, env=e).stdout
        if o != open(os.path.join(D, 'rules', f)).read(): diff.append(f)
    print('%-24s %-5s %5.0fs   %d rules, different: %s' % ('families.cpp', 'ERROR' if diff else 'ok', time.time() - t, len(L), diff or 'none')); bad += diff
print('all checks passed' if not bad else 'ERRORS: %s' % bad); sys.exit(bool(bad))
