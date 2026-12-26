"""Strict replay in a fresh directory. Supply pinned Mathlib via LEAN_PATH or lake env."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, re, subprocess, sys
here = Path(__file__).resolve().parent
os.chdir(here)
cfg = json.loads(Path('comparator.json').read_text())
challenge, solution = (cfg[k + '_module'] for k in ['challenge','solution'])
names = cfg['theorem_names']
assert set(cfg['permitted_axioms']) == {'propext','Classical.choice','Quot.sound'}
assert len(set(names)) == len(names) == 24
assert 'version 4.36.0,' in subprocess.check_output(['lean','--version'],text=True)
sources = {f.stem:f for f in Path('.').glob('*.lean')}
done = set()
def build(name):
    if name in done:
        return
    f = sources[name]
    src = f.read_text()
    assert src.startswith('module\n')
    for dep in re.findall(r'^(?:public )?import (\S+)',src,re.M):
        if dep.startswith('Mathlib.'):
            continue
        assert name != challenge and dep != challenge
        build(dep)
    flags = ['-DwarningAsError=true']
    if name == challenge:
        assert len(src.encode()) < 102400 and len(src.splitlines()) <= 1000
        assert src.count('sorry') == len(names)
        flags = []
    else:
        assert not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b',src)
    print('checking',name,flush=True)
    r = subprocess.run(['lean','-t','0',*flags,'-o',str(out/(name+'.olean')),str(f)],
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.stdout: print(r.stdout.rstrip(),flush=True)
    r.check_returncode()
    if name in (solution, "FiniteSteps"):
        audit = names if name == solution else [
            "Projective.HighLow.kernel_pair_bound", "Projective.HighLow.shells",
            "Projective.HighLow.radius_obstruction", "Projective.Branching.select_partition",
            "Projective.Branching.submodularity"]
        for t in audit:
            m = re.search(re.escape("'"+t+"'")+r' depends on axioms:\s*\[([^\]]+)\]',r.stdout)
            assert m and {a.strip() for a in m[1].split(',')} <= set(cfg['permitted_axioms']), t
    done.add(name)
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    os.environ['LEAN_PATH'] = tmp + os.pathsep + os.environ.get('LEAN_PATH','')
    build(solution)
    build("FiniteSteps")
    build(challenge)
    assert done == set(sources), sorted(set(sources)-done)
    print('Built',len(done)-1,'strict proof modules plus one statement module.',flush=True)
    if '--compare' in sys.argv:
        # Built-in and primitive roots used by Lean 4.36 Lake/CLI/Check.lean.
        prim = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
            Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
            List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"""
        roots = ['Quot','Quot.mk','Quot.lift','Quot.ind',*names,*cfg['permitted_axioms'],*prim.split()]
        for n in [challenge,solution]:
            dest = out/(n+'.ndjson')
            with open(dest,'wb') as stream:
                subprocess.run(['leanexport',n,'--',*roots],stdout=stream,check=True)
            with open(dest,'rb') as stream:
                print('export',n,hashlib.file_digest(stream,'sha256').hexdigest(),flush=True)
        subprocess.run(['lake','comparator','--challenge-from-export='+str(out/(challenge+'.ndjson')),
            '--solution-from-export='+str(out/(solution+'.ndjson'))],check=True)
        print('Comparator accepted',len(names),'targets from the locally generated exports.')
