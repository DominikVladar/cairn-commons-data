"""Reproduce everything. Needs g++ (C++17), Python 3, numpy; 2 cores, about 3 GB RAM.
  python3 run_all.py          full check
  python3 run_all.py --quick  PARTIAL check: lengths <= 34 only, does NOT cover the full claim"""
import subprocess,sys,time,re,resource
quick='--quick' in sys.argv; ok=True; t0=time.time()
def sh(c):
    r=subprocess.run(c,shell=True,capture_output=True,text=True)
    if r.returncode: print(r.stdout,r.stderr); sys.exit('command failed: '+c)
    return r.stdout
def chk(name,got,exp):
    global ok; g=got==exp; ok&=g
    print(f"[{'PASS' if g else 'FAIL'}] {name}\n       got {got}\n       expected {exp}   ({time.time()-t0:.0f}s)",flush=True)
for p in('search','indep5'): sh(f'g++ -std=c++17 -O3 -march=native -pthread {p}.cpp -o {p}')
chk('word vanishes on all pairs',sh('python3 check38.py').split()[-4:],['pairs','14400','failures','0'])
o=sh('python3 gen.py S5'); print('      ',o.strip()); chk('classes of size 120',re.search(r'\(120, (\d+)\)',o)[1],'104')
sh('python3 gen.py S4'); L0=open('S4.txt').read().split('\n',1); h=L0[0].split()
sols=lambda out:{int(a):int(b) for a,b in re.findall(r'L=(\d+) solutions=(\d+)',out)}
for b in(60,120,200):
    h[2]=str(b); open('S4_control.txt','w').write(' '.join(h)+'\n'+L0[1])
    mine={}
    for L in range(2,10): mine.update(sols(sh(f'./search S4_control.txt {L} {L} 64 all')))
    br=dict(eval(re.search(r'words (\[.*?\])',sh(f'python3 brute_force_control.py 4 {b} 9'))[1]))
    chk(f'control S_4, {b} failures allowed: counts for lengths 2..9',mine,{L:br.get(L,0) for L in range(2,10)})
top=34 if quick else 37
o=sh(f'./search S5.txt 1 {top}'); print(o)
chk(f'search: number of solutions for lengths 1..{top}',sols(o),{L:0 for L in range(1,top+1)})
m=14 if quick else 18
for s in(0,1):
    o=sh(f'./indep5 {m} 32 {1 if quick else 4} 2027 777 {s}'); print(o)
    chk(f'second program, set {s}, all lengths <= {2*m+1}: coincidences',re.findall(r'within: (\d+), between: (\d+)',o),[('0','0')])
print('peak memory of a child process: %.1f GB'%(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1e6))
print('ALL PASS' if ok else 'SOMETHING FAILED','(PARTIAL: lengths <= 34 only)' if quick else '(full check)')
