"""Run from this directory, under 'lake env' or with a preconfigured LEAN_PATH."""
from pathlib import Path
import os
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ['LEAN_PATH'] = os.pathsep.join([str(root), os.environ.get('LEAN_PATH','')])
def run(*cmd):
    print(' '.join(map(str, cmd)),flush=True)
    subprocess.run(cmd, check=True)

start = time.monotonic()
run(sys.executable,'verify.py')
run(sys.executable,'prepare.py')
for unit in ('Threshold','Checker','Local','ProofCheck','No3','No4','No5',
             'Dimension','Boxes','Results','Audit'):
    run('lean','-M','5000','-DwarningAsError=true','-o',unit+'.olean',str(root/(unit+'.lean')))
print(f'Checks passed in {time.monotonic()-start:.1f} seconds.')

