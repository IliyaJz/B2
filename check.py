"""Recompute deterministic results in an isolated copy. Run with python3 check.py."""
from pathlib import Path
import subprocess as sp,sys,shutil,csv,re,tempfile,collections
if not __debug__:raise RuntimeError("assertions required")
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    target=Path(tmp)/'copy'
    shutil.copytree(root,target)
    def call(cwd,*args):
        return sp.check_output([sys.executable,*args],cwd=target/cwd)
    def compare(file):
        assert (root/file).read_bytes()==(target/file).read_bytes(),file
    for name,filename in [('adaptive','adaptive'),('witness','results')]:
        assert call('experiments/sc',name+'.py')==(root/'experiments/sc'/f'{filename}.csv').read_bytes()
    print('SC schedules match')
    for file,n in [('B2-Stage-2B/evidence/axioms.log',40),('B2-Stage-2C/evidence/axioms_2c.log',14)]:
        lines=(root/file).read_text().splitlines()
        assert len(lines)==n
        for line in lines:
            if 'does not depend on any axioms' not in line:
                deps=line.split('depends on axioms: [')[1].rstrip(']').split(', ')
                assert set(deps)<={'propext','Classical.choice','Quot.sound'}
    print('Lean dependency reports checked')
    w=Path('experiments/external_wmm_check')
    call(w,'specialize.py')
    compare(w/'bounded.hpp')
    local=call('B2-Stage-2C','litmus/rc11_checker.py')
    assert b'ALL 21 LITMUS CHECKS' in local
    rows=list(csv.DictReader((root/w/'results.csv').open()))
    assert len(rows)==15 and all(x['expected']==x['observed'] for x in rows)
    for name,n in dict(d0=57910,d2=4928,mixed=22972,combined=432,seq_OK=72,torn_OK=72,arm=23).items():
        log=(root/w/'logs'/f'{name}.log').read_text()
        assert 'No errors were detected' in log and f'complete executions explored: {n}\n' in log
    for test in ['seq','torn']:
        for fence in ['NO_RELEASE','NO_ACQUIRE']:
            assert 'Assertion violation' in (root/w/'logs'/f'{test}_{fence}.log').read_text()
    print('Specialization, local cases and archived GenMC checks passed')
    gpu=Path('B2-Stage-2D/cuda')
    print(call(gpu,'summarize_gpu.py').decode())
    compare(gpu/'logs/summary.csv')
    call(gpu,'audit_ptx.py','logs/kernel.ptx','logs/audit.json')
    compare(gpu/'logs/audit.json')
    cpu=Path('B2-Q1-Bench')
    groups=collections.defaultdict(list)
    for width in [32,64]:
        for row in csv.DictReader((root/cpu/f'results/cpu{width}.csv').open()):
            group=tuple(int(row[x]) for x in 'width P R f T d_case L read_pct stall_us'.split())
            v,p,r,f,t,d,l,read,stall=group
            assert v==width and p>f and 0<=d<=p
            assert row['ok']=='1' and float(row['seconds'])>0
            if row['policy'] in ['Retention','Combined','Separate']:
                a=f if row['policy']=='Retention' else min(d,f)
                m=r+f+1+a//t
                assert int(row['slots'])==m
                assert int(row['model'])==m*l+r*v//8+8*(m-r+(2 if row['policy']=='Retention' else 6)*p)
            groups[group].append(row)
    for group,runs in groups.items():
        names={r['policy'] for r in runs}
        for seed in set(r['seed'] for r in runs):
            items=[x for x in runs if x['seed']==seed]
            assert len(items)==len(names) and {x['policy'] for x in items}==names
            assert len({(x['writes'],x['ops']) for x in items})==1
        for policy in names:
            pos=collections.Counter(x['pos'] for x in runs if x['policy']==policy and x['seed']!='0')
            assert len(pos)==len(names) and len(set(pos.values()))==1
    call(cpu,'summarize_paired.py')
    compare(cpu/'results/summary.csv')
    print(call(cpu,"counts.py").decode())
    for variant in ("equal","control"):
        script=(root/cpu/"summarize_paired.py").read_text().replace("(64,32)", "(0,)").replace("cpu{width}",variant).replace("results/summary.csv","results/"+variant+"_summary.csv")
        call(cpu,"-c",script)
        compare(cpu/("results/"+variant+"_summary.csv"))
    print('CPU cases',len(groups),'rows',sum(map(len,groups.values())))
    print('Evidence checks passed')
