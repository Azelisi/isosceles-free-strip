# independent check: breadth-first over words, every new triple tested directly from the definition
import sys
from itertools import combinations
def iso(P,Q,R):
    if (Q[0]-P[0])*(R[1]-P[1])==(R[0]-P[0])*(Q[1]-P[1]): return False
    d=lambda A,B:(A[0]-B[0])**2+(A[1]-B[1])**2
    x,y,z=d(P,Q),d(Q,R),d(P,R)
    return x==y or y==z or x==z
for k in range(2,int(sys.argv[1])+1):
    level=[(v,) for v in range(k)]; L=1
    while True:
        new=[]
        for w in level:
            n=len(w)
            for v in range(k):
                if v==w[-1]: continue
                N=(n,v)
                if not any(iso((i,w[i]),(j,w[j]),N) for i,j in combinations(range(n),2)): new.append(w+(v,))
        if not new: break
        level=new; L+=1
    print(k,L,len(level),level[0],flush=True)
