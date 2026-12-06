"""Exact (SymPy) checks of the algebra used in the Lean proofs.

Nothing here uses Lean. Run: python validation/symbolic_check.py
"""
import json, os, sys
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
results, fails = {}, []

def report(name, ok, detail=""):
    results[name] = dict(passed=bool(ok), detail=str(detail))
    print(("PASS " if ok else "FAIL ") + name, detail)
    if not ok: fails.append(name)

s33 = sp.sqrt(33)
x3 = sp.sqrt((15 - s33) / 6)
kappa3 = 3 * x3 * (2 - x3**2)

# --- the constant for three equally spaced oscillators -------------------------------------
report("x3 solves 3 x^4 - 15 x^2 + 16 = 0", sp.simplify(3 * x3**4 - 15 * x3**2 + 16) == 0)
report("kappa3^2 = (69 - 11 sqrt 33)/2", sp.simplify(kappa3**2 - (69 - 11 * s33) / 2) == 0)
report("1.7 < kappa3 < 1.71", sp.Rational(17, 10) < kappa3 < sp.Rational(171, 100), sp.N(kappa3, 20))

u, D = sp.symbols("u Delta", positive=True)
f3 = 3 * u**2 / (u + 2 * sp.sqrt(u**2 - D**2))          # N u^2 / sum sqrt(u^2 - d_i^2), d = (D, 0, -D)
crit = sp.diff(f3, u).subs({u: x3, D: 1})
report("u = x3 Delta is a critical point of the three-oscillator ratio (40 digits)",
       abs(sp.N(crit, 40)) < sp.Float("1e-35"), sp.N(crit, 5))
val = sp.simplify(f3.subs(u, x3 * D) / D)
report("the ratio at u = x3 Delta equals kappa3 Delta", abs(sp.N(val - kappa3, 40)) < sp.Float("1e-35"), sp.N(val, 20))
# the inequality  kappa3 Delta (u + 2y) <= 3u^2  with y^2 = u^2 - Delta^2, on an exact rational grid
ok = True
for k in range(1, 400):
    uu = 1 + sp.Rational(k, 40)
    yy = sp.sqrt(uu**2 - 1)
    ok &= bool(sp.N(3 * uu**2 - kappa3 * (uu + 2 * yy), 30) > -sp.Float("1e-25"))
report("kappa3 (u + 2 sqrt(u^2 - 1)) <= 3 u^2 on 399 rational points u in (1, 11)", ok)

# --- two oscillators -----------------------------------------------------------------------
dl = sp.symbols("delta", positive=True)
f2 = 2 * u**2 / (2 * sp.sqrt(u**2 - dl**2))
report("two oscillators: the ratio is minimized at u = sqrt 2 delta with value 2 delta",
       sp.simplify(sp.diff(f2, u).subs(u, sp.sqrt(2) * dl)) == 0 and sp.simplify(f2.subs(u, sp.sqrt(2) * dl) - 2 * dl) == 0)

# --- two clusters: Cauchy-Schwarz followed by a perfect square ---------------------------------
p, q, a, U = sp.symbols("p q a U", positive=True)                  # U stands for u^2
P2, Q2 = U - (q * a)**2, U - (p * a)**2
lhs = (p**2 + q**2) * (P2 + Q2) * a**2
rhs = U**2 - (U - (p**2 + q**2) * a**2)**2
report("two clusters: (p^2+q^2)(P^2+Q^2) a^2 = u^4 - (u^2 - (p^2+q^2) a^2)^2", sp.expand(lhs - rhs) == 0)
uu = a * sp.sqrt(p**2 + q**2)
attain = (p + q) * uu**2 - (p + q) * a * (p * sp.sqrt(uu**2 - (q * a)**2) + q * sp.sqrt(uu**2 - (p * a)**2))
report("two clusters: u = a sqrt(p^2+q^2) attains equality at K = (p+q) a", sp.simplify(attain) == 0)

# --- the chord bound behind `locks_of_spread_le` -------------------------------------------------
A, B, d = sp.symbols("A B d", real=True)
U2 = A**2 + B**2
report("chord identity: (u^2-d^2)(a+b)^2 - (u^2+(b-a)d)^2 = 2u^2 (a-d)(b+d) when u^2 = a^2+b^2",
       sp.expand((U2 - d**2) * (A + B)**2 - (U2 + (B - A) * d)**2 - 2 * U2 * (A - d) * (B + d)) == 0)
ds = sp.symbols("d1:5", real=True)
devs = list(ds) + [-sum(ds)]                                       # five deviations with zero sum
chords = sum((U2 + (B - A) * di) / (A + B) for di in devs)
report("chord sum: five chords with zero total deviation add up to 5 u^2/(a+b)",
       sp.simplify(chords - 5 * U2 / (A + B)) == 0)

# --- the identity behind `spread_le_of_locks` ------------------------------------------------------
P, Q = sp.symbols("P Q", real=True)
report("Lagrange identity: (aQ - bP)^2 = (a^2+P^2)(b^2+Q^2) - (ab+PQ)^2",
       sp.expand((A * Q - B * P)**2 - ((A**2 + P**2) * (B**2 + Q**2) - (A * B + P * Q)**2)) == 0)

# --- four equally spaced oscillators ------------------------------------------------------------------
s73 = sp.sqrt(73)
kappa4 = sp.sqrt((595 + 73 * s73) / 216)
t0 = (10 + s73) / 6
x = sp.symbols("x")
report("kappa4 is a root of 108 x^4 - 595 x^2 - 81", sp.simplify(108 * kappa4**4 - 595 * kappa4**2 - 81) == 0,
       sp.N(kappa4, 20))
Tt, Dd = sp.symbols("T Delta", positive=True)
k4 = kappa4**2
lhs = 16 * Tt**4 - 16 * k4 * Dd**2 * Tt**3 + 20 * k4 * Dd**4 * Tt**2 + 4 * k4**2 * Dd**8
rhs = (Tt - t0 * Dd**2)**2 * (16 * Tt**2 + (250 - 2 * s73) / 27 * Dd**2 * Tt + (1177 + 115 * s73) / 162 * Dd**4)
report("four oscillators: the gap polynomial is a perfect square times a positive quadratic",
       sp.simplify(sp.expand(lhs - rhs)) == 0)
f4 = 4 * u**2 / (2 * sp.sqrt(u**2 - sp.Rational(9, 4)) + 2 * sp.sqrt(u**2 - sp.Rational(1, 4)))
report("four oscillators: the ratio at u^2 = (10 + sqrt 73)/6 equals kappa4 and is stationary (40 digits)",
       abs(sp.N(f4.subs(u, sp.sqrt(t0)) - kappa4, 40)) < sp.Float("1e-35")
       and abs(sp.N(sp.diff(f4, u).subs(u, sp.sqrt(t0)), 40)) < sp.Float("1e-35"))

# --- the concavity step behind `centred_bound` -----------------------------------------------------------
uu_, aa_, bb_ = sp.symbols("u a b", real=True)
report("concavity identity: (u^2 + ab)^2 - (u^2 - a^2)(u^2 - b^2) = u^2 (a + b)^2",
       sp.expand((uu_**2 + aa_ * bb_)**2 - (uu_**2 - aa_**2) * (uu_**2 - bb_**2) - uu_**2 * (aa_ + bb_)**2) == 0)
xx = sp.symbols("x", positive=True)
c4 = 2 * xx**2 / (xx + sp.sqrt(xx**2 - 1))                       # N = 4, outliers at +-1, two at the centre
report("N = 4 centred: the ratio is stationary at x = 2/sqrt 3 with value 8/(3 sqrt 3)",
       sp.simplify(sp.diff(c4, xx).subs(xx, 2 / sp.sqrt(3))) == 0
       and sp.simplify(c4.subs(xx, 2 / sp.sqrt(3)) - 8 / (3 * sp.sqrt(3))) == 0)

json.dump(results, open(os.path.join(HERE, "symbolic_results.json"), "w"), indent=1)
print(f"\n{len(results) - len(fails)}/{len(results)} checks passed")
sys.exit(0 if not fails else 1)
