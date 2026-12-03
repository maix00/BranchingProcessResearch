#!/usr/bin/env python3
"""Native build/axiom checks; the independent Comparator is a separate command."""
from pathlib import Path
import json,subprocess,sys
root=Path(__file__).resolve().parents[1]
module='Results.NBranchingRandomWalk.Solution'
subprocess.run(['lake','build',module],cwd=root,check=True)
checks=[(module,json.loads((root/'Results/NBranchingRandomWalk/comparator.json').read_text())['theorem_names']),
        ('Results.NBranchingRandomWalk.ModelBridge',json.loads((root/'Results/NBranchingRandomWalk/model-bridge-axioms.json').read_text()))]
for module,names in checks:
    log=root/('.lake/'+module.rsplit('.',1)[1]+'-axioms.log')
    result=subprocess.run(['lake','env','lean',module.replace('.', '/')+'.lean'],cwd=root,capture_output=True,text=True)
    log.write_text(result.stdout+result.stderr)
    if result.returncode:sys.exit(result.returncode)
    subprocess.run([sys.executable,str(root/'.lake/packages/BranchingProcess/scripts/check-lean-axioms.py'),str(log),'--expected',*names],cwd=root,check=True)
