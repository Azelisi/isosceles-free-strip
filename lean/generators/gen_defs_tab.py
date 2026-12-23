# prints the packed table okT of Five/Defs.lean
g=[0,4,3,3,3,3,3,3,4,3,4,3,3,2,3,2,2,3,2,3,2,3]+[2]*60
T=0
for L in range(0,52):
    for e in range(8):
        F=0
        for n in range(1,52):
            if L>n: continue
            c=L+e-2
            if e<7 or True:
                ok = c+g[n-L]>=L+g[n]+1 and (L==n or c<=L+g[L]) and (n!=2*L or 2*c>=n+g[n]+1)
            if ok: F|=1<<n
        T|=F<<(64*(8*L+e))
print(hex(T))
