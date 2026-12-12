# Interval check of the master inequality on 42.8 <= L <= 150, all K in [9/4, 5/2] at once.
# mode "pt": K fixed. mode "mix": valid for every K in [Klo,Khi] at once:
#   left side H m is increasing in H (d/dH = m0 - 4H/x > 0), so use Klo;
#   X > 0 is decreasing in H, so X^2 uses Klo; RT, E, B are increasing in delta, so use Khi.
import sys
from mpmath import iv
iv.dps = 25
ln2 = iv.log(2); pi = iv.pi
eul = iv.mpf(['0.5772156649015328', '0.5772156649015329'])
a1 = 1 - eul - ln2
def q(s): return iv.mpf(s)
def margin(L, Klo, Khi):
    l = iv.log(L); D = L - 2*l
    Hlo = D**2 + Klo*L; Hhi = D**2 + Khi*L
    V = 3*iv.sqrt(L); sg = pi/V; u = L - V
    dlo = Hlo*iv.exp(-L); d = Hhi*iv.exp(-L)
    X = L - iv.log(Hlo) - iv.log(pi) + a1
    Xmin = L - iv.log(Hhi) - iv.log(pi) + a1
    RT = (d*(L**2+3*L) + d*(q(8)/3*L**3+33*L**2+136*L+250) + q('0.1')*d
          + q('0.06')*d*(1+d)*(q('0.25')+sg**2)
          + q('2.02')*d*(iv.exp(V)+iv.exp(V/2)*V**2/(8*pi)+q('2.4')*(V**2/2+q('0.04'))/ln2)
          + q('0.5')*d*(1+d)*(sg**2+sg+q('0.25'))*iv.exp(V/2))
    T = X**2 + 1 + pi**2/12 + 2*V**2/pi**2 + q('0.08') + RT
    E = (L+V+1)/ln2*(1+d)*iv.log(4)*((u+2)*iv.exp(-u/2)+u/ln2*(u/2+q('0.75'))*iv.exp(-2*u/3)+3*iv.exp(-u))
    B = q('0.8')*d*iv.exp(-5*u)
    m0 = 2*(q('0.5') - q('9.55')/V**2 - iv.exp(-V)) - L**2/(2*pi*iv.exp(L/2))
    m = m0 - 2*dlo
    slope = m0 - 4*d            # lower bound of d(Hm)/dH on [Hlo,Hhi]
    return (Hlo*m - (iv.sqrt(T)+iv.sqrt(E)+iv.sqrt(B))**2).a, Xmin.a, slope.a, (L**2-Hhi).a
def run(Klo, Khi, lo, hi, n):
    Klo=q(Klo); Khi=q(Khi); lo=q(lo); hi=q(hi); w=None; wa=None; xm=None; sm=None; hm=None
    for i in range(n):
        a = lo + (hi-lo)*i/n; b = lo + (hi-lo)*(i+1)/n
        v, x, s, h = margin(iv.mpf([a.a, b.b]), Klo, Khi)
        if w is None or v < w: w, wa = v, a.a
        if xm is None or x < xm: xm = x
        if sm is None or s < sm: sm = s
        if hm is None or h < hm: hm = h
    print("K in [%s,%s] L in [%s,%s] cells=%d: min margin >= %s (cell at %s); min X >= %s; min slope >= %s; min L^2-H >= %s" % (Klo.a,Khi.b,lo.a,hi.b,n,w,wa,xm,sm,hm)); sys.stdout.flush()
if __name__ == "__main__":
    n = int(sys.argv[1])
    run('2.25','2.25','42.8','150',n)
    run('2.5','2.5','42.8','81',n)
    run('2.5','2.5','42.8','150',n)
    run('2.25','2.5','42.8','150',n)
