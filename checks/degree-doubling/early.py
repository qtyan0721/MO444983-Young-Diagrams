from recover import *
def states(p,tag,Y):
    # special branch r=2, known M1=0, M2=1, M3=0, M5 same as given input
    C=[[0,0,1,0,0,Y[1]]+[0]*(p-6)]
    for q in range(4,p,2):
        h=q+3
        R=[]
        for M in C:
            y=B(charge(M),tag,h)
            for t in range(p):
                m=M[:];m[q]=t
                if h<p:m[h]=h*(Y[0][h]-y[h]+2*t)%p
                k=h+1 if h<p else h
                if B(charge(m),tag,k)[h:k+1]==Y[0][h:k+1]:R.append(m)
        C=R
        print(q,len(C))
    return C
