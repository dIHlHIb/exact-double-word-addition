"""Exact checks of the addition extremum. Uses only the standard library."""
from bisect import bisect_left
from fractions import Fraction as F
from pathlib import Path
import csv
import sys


def maximum(u):
    return (3-4*u)/(1+6*u-3*u**2+4*u**3)


def example(u):
    return 1+2*u, -u+u*u, 5*u, -4*u*u+4*u**3


def earlier(u):
    return 1+2*u, -u+u*u, 9*u, -6*u*u-8*u**3


def evaluate(p, data, away=False):
    u = F(1, 1 << p)

    def rn(x):
        if not x:
            return F(0)
        n, d = abs(x.numerator), x.denominator
        k = n.bit_length()-d.bit_length()
        if n << max(-k, 0) < d << max(k, 0):
            k -= 1
        step = 2*u*F(2)**k
        if away:
            m = abs(x)/step+F(1,2)
            return (1 if x>0 else -1)*(m.numerator//m.denominator)*step
        return round(x/step)*step

    x, a, y, b = data
    assert all(rn(t)==t for t in data)
    assert rn(x+a)==x and rn(y+b)==y
    s = rn(x+y)
    r = x+y-s
    assert rn(r)==r
    v = rn(a+b)
    w = rn(r+v)
    z = rn(s+w)
    f = rn(w-rn(z-s))
    assert z+f==s+w
    err = abs(z+f-x-y-a-b)/((abs(x+a)+abs(y+b))*u**2)
    if p>=3 and not away:
        assert err<=maximum(u)
    return (z, f), err


def three_bits():
    # Units of 1/1024. Retain only inputs with both lows above u^2/4.
    table = [0, 1, 2, 3] + [n << k for k in range(12) for n in range(4, 8)]

    def rn(z):
        if z < 0:
            return -rn(-z)
        j = bisect_left(table, z)
        if table[j] == z:
            return z
        a, b = table[j-1:j+1]
        if 2*z != a+b:
            return a if 2*z < a+b else b
        return a if (a//(b-a))%2 == 0 else b

    pairs = [(x, a) for x in table if 64 <= x < 2048 for t in table
             if 4 < t <= 128 for a in (-t, t) if rn(x+a)==x]
    count, hits = 0, []
    for x, a in pairs:
        if x < 1024:
            continue
        for Y, B in pairs:
            if Y > x:
                continue
            for sign in (-1, 1):
                y, b = sign*Y, sign*B
                s = rn(x+y)
                r = x+y-s
                v = rn(a+b)
                w = rn(r+v)
                z = rn(s+w)
                f = rn(w-rn(z-s))
                assert z+f == s+w
                count += 1
                ratio = F(64*abs(z+f-x-a-y-b), abs(x+a)+abs(y+b))
                assert ratio <= F(320,219)
                if abs(v)==160:
                    assert abs(r)!=192
                    assert abs(a+b)<=168
                if ratio == F(320,219):
                    hits.append((x, a, y, b))
    assert hits == [(1280, -112, 640, -56)] and count == 116440
    print("grid", 3, count, len(hits))


def main():
    if not __debug__:
        raise SystemExit("Use ordinary Python with assertions enabled.")
    three_bits()
    two = (F(1),F(1,8),F(3,16),F(3,128))
    assert evaluate(2,two)[1] == F(176,171) > maximum(F(1,4)) == F(16,19)
    # Rounded observations from Kairn, AddFast22.v (d7e08089).
    table = [round(100*maximum(F(1,1<<p))) for p in range(3,8)]
    assert table == [146,202,243,269,284]
    print("Kairn comparison in hundredths for p=3..7", table)
    for p in range(3, 201):
        u = F(1, 2**p)
        other = (1+2*u,-u,3*u,-u*u)
        assert evaluate(p,other,True)[1] == 3/(1+4*u-u*u) > maximum(u)
        assert maximum(u) < (3+4*u)/(1+u)**2 < 3
        x, a, y, b = example(u)
        out, val = evaluate(p, (x, a, y, b))
        assert val == maximum(u) and out == (1+6*u, 0)
        assert evaluate(p, (-2*y,-2*b,-2*x,-2*a))[1] == val
        assert evaluate(p, (x,a,-y,-b))[1] < val
        if p >= 5:
            old = evaluate(p, earlier(u))[1]
            assert old == (3-8*u)/(1+10*u-5*u**2-8*u**3) < val
        if p in (3,4,8,11,24,53):
            print("p",p,"coefficient",val,float(val))
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text().splitlines()
        assert len(lines) == 7
        for p, line in enumerate(lines[:5], 4):
            mode, precision, count, hits = line.split()
            assert mode=="grid" and int(precision)==p and int(count)>0 and hits=="1"
            print(line)
        with Path(__file__).with_name("vectors.csv").open() as f:
            csvrows = list(csv.reader(f))
        assert len(csvrows)==2
        for line, builder, row in zip(lines[5:], (earlier, example), csvrows):
            mode,*vals = line.split()
            *inputs,z,f = [F(float.fromhex(t)) for t in vals]
            assert mode=="pair" and tuple(inputs)==builder(F(1,2**53))
            assert inputs==[F(float.fromhex(t)) for t in row]
            out, val = evaluate(53, inputs)
            assert out == (z,f)
            print("binary64", builder.__name__, val, float(val))
    print("All requested checks passed.")


if __name__=="__main__":
    main()
