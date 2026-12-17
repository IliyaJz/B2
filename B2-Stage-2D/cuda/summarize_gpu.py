"""Regenerate tables and verify crossed CUDA design with Python 3.8+."""
from collections import defaultdict, Counter
from itertools import product
from statistics import median
import csv

policies = ('retention', 'separate', 'combined')
keys = ('blocks','lanes','root_bits','R','f','T','d','payload_bytes','ops')
counts = Counter()
ops = Counter()
groups = defaultdict(dict)
with open('logs/raw.csv') as src:
    for row in csv.DictReader(src):
        config = tuple(int(row[k]) for k in keys)
        blocks, lanes, bits, R, f, T, d, L, n = config
        p = blocks * lanes
        v, seed = row['variant'], int(row['seed'])
        assert 0 <= seed <= 15 and policies[(int(row['position'])+seed+2)%3] == v
        assert int(row['torn_reads']) == 0 and int(row['conservation_ok']) == 1
        assert p == int(row['threads']) and p>f and d<=p and float(row['wall_ms'])>0
        assert R+f+1+(f if v=='retention' else min(d,f))//T == int(row['M'])
        assert int(row['S']) + R == int(row['M'])
        assert n % p == 0 and (v,seed) not in groups[config]
        groups[config][v,seed] = row
        group = 'warmup' if not seed else ('original' if n==10*p else 'extended')
        counts[group]+=1
        ops[group]+=n

expected = {(b,l,w,r,2,t,0,L,b*l*10) for (b,l), w,r,t,L in
            product([(2,16),(4,16),(16,2),(32,1)], [32,64],[8,16,32],[4,16],[1024,4096])}
for b in [2,16,32]:
    expected.update([(b,32//b,32,32,2,4,0,4096,2048),(b,32//b,64,4,4,1,2,256,4096)])
expected.add((8,1,32,8,4,2,0,1024,4096))
assert expected == groups.keys()
print('launches',dict(counts),'transforms',dict(ops))
with open('logs/summary.csv','w',newline='') as dst:
    writer = csv.writer(dst)
    writer.writerow([*keys,'variant','M','median_ops_s','q1','q3','retries_per_op','median_ms',
                     'paired_ratio','lo96','hi96','sc_probes','relaxed_hints','blocks_per_sm'])
    for cfg, g in groups.items():
        for v in policies:
            assert (v,0) in g
            rows = [g[v,s] for s in range(1,16)]
            assert Counter(r['position'] for r in rows) == {'0':5,'1':5,'2':5}
            def med(k): return median(float(row[k]) for row in rows)
            ts = sorted(float(row['throughput_ops_s']) for row in rows)
            ratios = sorted(float(row['throughput_ops_s'])/float(g['retention',s]['throughput_ops_s'])
                            for s,row in enumerate(rows,1))
            writer.writerow([*cfg,v,rows[0]['M'],ts[7],ts[3],ts[11],med('avg_retries'),med('wall_ms'),
                             ratios[7],ratios[3],ratios[11],med('avg_dir_sc_probes'),
                             med('avg_dir_rlx_hints'),rows[0]['occupancy_blocks_per_sm']])
