"""Replay in a fresh directory using the pinned FormalConjectures checkout."""
from pathlib import Path
import os,sys,hashlib,json,subprocess,tempfile,shutil,re
src=Path(__file__).resolve().parent
fc=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path.home()/'open-math-agents/.oma/formal-conjectures'
expected='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
def require(cond,msg):
 if not cond:raise SystemExit(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_logs(path):
 names=[f'Leaf{i:02}.OMA.solution' for i in range(1,19)]+['Audit78.strongProof','Audit78.ordinaryProof']
 for name in names:
  f=path/'logs'/((name.split('.')[0] if name.startswith('Leaf') else 'Complete')+'.log')
  matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",f.read_text())
  require(len(matches)==1 and set(matches[0].split(', '))=={'propext','Classical.choice','Quot.sound'},'Unexpected axioms: '+name)
 print('All 18 leaves and both final declarations use only the three standard axioms.')
if __name__=='__main__':
 if len(sys.argv)>1 and sys.argv[1]=='--check-logs':check_logs(src);sys.exit(0)
 require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()==expected,'Wrong FormalConjectures revision')
 require(sha(fc/'FormalConjectures/ErdosProblems/78.lean')=='98b16e4055e53b1d9aed89702015a4e479aacc6c05429e0de35485afd7c0cd86','Statement mismatch')
 lean=Path(os.environ.get('LEAN',str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))).resolve()
 require('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in subprocess.check_output([lean,'--version'],text=True),'Wrong Lean version')
 out=Path(tempfile.mkdtemp(prefix='li-replay-',dir=src)); print('Build directory:',out,flush=True)
 manifest=json.loads((src/'inputs.json').read_text());require(len(manifest['sha256'])==30,'Wrong input count')
 for f,digest in manifest['sha256'].items():
  require(Path(f).parent.as_posix() in ('proofs','reductions') and sha(src/f)==digest,'Source mismatch: '+f)
  (out/f).parent.mkdir(exist_ok=True);shutil.copyfile(src/f,out/f)
 shutil.copyfile(src/'closure.py',out/'closure.py')
 env=os.environ.copy();env['LEAN']=str(lean);env['LEAN_PATH']=os.pathsep.join(map(str,[out,fc/'.lake/build/lib/lean',*sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))]))
 subprocess.run([sys.executable,'closure.py'],cwd=out,env=env,check=True)
 require(json.loads((out/'inputs.json').read_text())==manifest,'Dependency tree changed')
 require(sha(out/'Complete.lean')==sha(src/'Complete.lean'),'Entry point changed')
 check_logs(out)
