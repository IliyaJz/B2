import csv,statistics,collections,math
cases=collections.defaultdict(lambda:collections.defaultdict(dict))
for width in (64,32):
    with open(f'results/cpu{width}.csv') as f:
        for row in csv.DictReader(f):
            assert row['ok']=='1'
            if row['seed']=='0':continue
            group=tuple(row[x] for x in 'width P R f T d_case L read_pct stall_us'.split())
            runs=cases[group][row['policy']]
            assert row['seed'] not in runs
            runs[row['seed']]=(int(row['ops'])/float(row['seconds']),int(row['retries'] or 0)/int(row['writes']),float(row['seconds']))
with open('results/summary.csv','w') as f:
    out=csv.writer(f)
    out.writerow('width P R f T d_case L read_pct stall_us policy n ops_s q1 q3 ratio lo hi retries_write seconds'.split())
    for group,pols in cases.items():
        for name,runs in pols.items():
            ref=pols['Retention']
            assert runs.keys()==ref.keys()
            n=len(runs)
            assert n in (18,6)
            vals,retries,times=zip(*runs.values())
            ratios=sorted(v[0]/ref[i][0] for i,v in runs.items())
            k=max(j for j in range(n) if 2*sum(math.comb(n,i) for i in range(j))<=0.05*2**n)
            a,med,b=statistics.quantiles(vals,method='inclusive')
            out.writerow([*group,name,n,*[round(x,6) for x in [med,a,b,statistics.median(ratios),ratios[k-1],ratios[-k]]],round(statistics.median(retries),6) if name in ('Retention','Separate','Combined') else '',round(statistics.median(times),6)])
