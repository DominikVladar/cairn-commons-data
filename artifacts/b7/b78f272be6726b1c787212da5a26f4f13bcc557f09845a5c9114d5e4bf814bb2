"""Reproduce everything. Needs g++ (C++17), Python 3, numpy; 2 cores, about 3 GB RAM.   python3 run_all.py"""
import subprocess,sys,time,re,resource
ok=True; t0=time.time(); W="xxxxyxxxYXXXXyXXXXXXXYXXXyxxxxYxxx"
def sh(c):
    r=subprocess.run(c,shell=True,capture_output=True,text=True)
    if r.returncode: print(r.stdout,r.stderr); sys.exit('command failed: '+c)
    return r.stdout
def chk(name,got,exp):
    global ok; g=got==exp; ok&=g
    print(f"[{'PASS' if g else 'FAIL'}] {name}\n       got {got}\n       expected {exp}   ({time.time()-t0:.0f}s)",flush=True)
sols=lambda o:{int(a):int(b) for a,b in re.findall(r'L=(\d+) solutions=(\d+)',o)}
for p in('search','indep_sl32'): sh(f'g++ -std=c++17 -O3 -march=native -pthread {p}.cpp -o {p}')
chk('word vanishes on all pairs',sh('python3 check34.py').strip(),'group order 168 length 34 pairs 28224 failures 0')
o=sh('python3 gen.py L3'); print('      ',o.strip()); chk('number of automorphisms',re.search(r'\|Aut\| (\d+)',o)[1],'336')
sh('python3 gen.py S4'); mine={}
for L in range(2,13): mine.update(sols(sh(f'./search S4.txt {L} {L} 64 all')))
br=dict(eval(re.search(r'words (\[.*?\])',sh('python3 brute_force_control.py 4 5 12'))[1]))
chk('control S_4: counts for lengths 2..12',mine,{L:br.get(L,0) for L in range(2,13)})
o=sh('./search L3.txt 1 34'); print(o)
chk('search: number of solutions for lengths 1..34',sols(o),{**{L:0 for L in range(1,34)},34:136})
chk('all printed length-34 solutions have 0 failures',set(re.findall(r'fails=(\d+)',o)),{'0'})
o=sh('./indep_sl32 16 17 40 2027'); print(o)
chk('second program, all lengths <= 33: coincidences',re.findall(r'<=16: (\d+) ; len 17 vs len<=16: (\d+)',o),[('0','0')])
print('peak memory of a child process: %.1f GB'%(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1e6))
print('ALL PASS' if ok else 'SOMETHING FAILED')
