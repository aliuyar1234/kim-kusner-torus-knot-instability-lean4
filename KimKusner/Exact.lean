module

/-! Integer bounds for a nonuniform mesh. This code uses just Nat operations
so that the Lean kernel can reduce short blocks by definitional equality. -/

@[expose] public section
namespace KimKusner.Exact

def Q : Nat := 1000000000000
def pi2 : Nat := 9869604401089
def bias : Nat := 10000 * Q
def bad : Nat := Q * Q

-- The coefficients are 20!/(2k)!. The last even term is used only for the lower bound.
def oddTerms (a : Nat) : Nat :=
  1216451004088320000 * Q^9 * a + 3379030566912000 * Q^7 * a^3 +
  670442572800 * Q^5 * a^5 + 27907200 * Q^3 * a^7 + 380 * Q * a^9

def evenTerms (a : Nat) : Nat :=
  101370917007360000 * Q^8 * a^2 + 60339831552000 * Q^6 * a^4 +
  5079110400 * Q^4 * a^6 + 116280 * Q^2 * a^8

def down (x d : Nat) : Nat :=
  let y := pi2*x*x/(d*d)
  (oddTerms y - (evenTerms (y+2) + (y+2)^10))/(2432902008176640000 * Q^9)

def up (x d : Nat) : Nat :=
  let y := pi2*x*x/(d*d)
  (oddTerms (y+2) - evenTerms y)/(2432902008176640000 * Q^9) + 1

structure Span where
  lo : Nat
  hi : Nat
  den : Nat
  deriving Repr

def Span.center (x : Span) := 2*((x.lo+x.den)/(2*x.den))*x.den
def Span.lower (x : Span) := down (min (max (x.lo-x.center) (x.center-x.hi))
  (x.center+2*x.den-x.hi)) x.den
def Span.upper (x : Span) := up (min x.den (max (x.center-x.lo) (x.hi-x.center))) x.den

structure Box where
  p : Nat
  k : Nat
  neg : Bool
  h : Span
  top : Nat
  bot : Nat
  size : Nat
  deriving Repr

namespace Box

def den (g : Box) (i : Nat) := g.bot*i+2*g.top*(g.size-i)

-- Consecutive nodes t_i = T i/(i + 2T(N-i)), where z = π t and T = top/bot.
def mesh (g : Box) (i : Nat) : Span :=
  ⟨g.top*i*g.den (i+1),g.top*(i+1)*g.den i,g.den i*g.den (i+1)⟩

def lower (g : Box) (t : Span) :=
  down (g.h.hi*t.lo) (g.h.den*t.den)*g.h.den^2/g.h.hi^2

def upper (g : Box) (t : Span) :=
  if g.h.lo == 0 then (pi2+1)*t.hi^2/(2*t.den^2)+1
  else up (g.h.lo*t.hi) (g.h.den*t.den)*g.h.den^2/g.h.lo^2+1

def phase (g : Box) (j : Nat) (t : Span) : Span :=
  ⟨t.lo*g.p+2*j*t.den,t.hi*g.p+2*j*t.den,t.den*g.p⟩

def wave (g : Box) (j : Nat) (t : Span) : Span :=
  let n := g.h.den*t.den
  let c := (2*g.p+2*(g.p/2)*j)*n
  let x := g.h.lo*g.k*t.lo
  let y := g.h.hi*g.k*t.hi
  if g.neg then ⟨c-y,c-x,g.p*n⟩ else ⟨c+x,c+y,g.p*n⟩

def mass (g : Box) (b : Nat) :=
  ((1000-b)*g.h.den^2+b*g.h.hi^2)*Q/(1000*g.h.den^2)+1

def lambda (g : Box) := (g.k*g.h.hi)^2*Q/(g.p*g.h.den)^2+1

end Box

def weight (b u v : Nat) := (1000-b)*u+b*v
def low (a b u v : Nat) := min (weight a u v) (weight b u v)
def high (a b u v : Nat) := max (weight a u v) (weight b u v)
def factor (b : Nat) := if b ≤ 500 then b*(1000-b) else 250000

-- Upper bound for width * (p/d - n/e), in units of 1/Q with an additive bias.
def pay (t : Span) (p d n e : Nat) : Nat :=
  let u := Q*(t.hi-t.lo)
  if d*e == 0 then bad else bias+1+u*p/(t.den*d)-u*n/(t.den*e)

def slope (t : Span) (b x y u v U V : Nat) : Nat :=
  pay t ((x-y)*1000000*Q) ((weight b u v)^2) ((y-x)*1000000*Q) ((weight b U V)^2)

def quad (t : Span) (a b m l u v w U V W : Nat) : Nat :=
  let d := low a b u v
  let D := high a b U V
  let r := max ((U-v)*1000*Q/low a b U v) ((V-u)*1000*Q/low a b u V) + 1
  let f := (4*Q-w)*m*factor b*r^2+l*Q^3*1000000
  let g := Q^3*1000*d
  let x := m*U*V*1000
  let y := low a b U V*Q^2
  let h := Q*low a b U V*d^2
  pay t (f*h+W*(x-y)*1000000*g) (g*h) (w*(y-x)*1000000) (Q*low a b U V*D^2)

-- a=b: the left or right slope test; a<b: the second variation throughout [a,b]/1000.
def entry (g : Box) (a b : Nat) (right : Bool) (j i : Nat) : Nat :=
  let t := g.mesh i
  if j == 0 && 4*t.hi ≤ t.den then
    if a == b then if right then bias else pay t 3 16 0 1
    else pay t (8*Q+810*g.lambda) (720*Q) 0 1
  else
    let u := g.lower t
    let U := g.upper t
    let v := (g.phase j t).lower
    let V := (g.phase j t).upper
    if a == b then
      if right then slope t a V u u v U V else slope t a U v u v U V
    else
      let w := g.wave j t
      quad t a b (g.mass a) g.lambda u v w.lower U V w.upper

def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + f n

def cap (p : Nat) := if p = 3 then 10 else 3
def pieces (p : Nat) := if p = 3 then 6 else if p = 4 then 3 else 1

structure Plan where
  box : Box
  start : Nat
  step : Nat
  count : Nat
  deriving Repr

def plan (p i : Nat) (h : Span) (top bot size : Nat) : Box :=
  let v := (p/2*i)%p
  if p = 3 ∨ 2*v > p then ⟨p,p-v,true,h,top,bot,size⟩ else ⟨p,v,false,h,top,bot,size⟩

def single (p i j : Nat) : Plan :=
  let q := i+p*j
  let g := plan p i ⟨p,p,q⟩ q p
  if p = 3 then
    if q = 4 then ⟨g 1024,440,10,0⟩
    else ⟨g 512,if q = 5 then 400 else if q = 7 then 380 else 360,8,5⟩
  else if p = 4 then ⟨g 128,330,40,5⟩ else ⟨g 64,320,55,4⟩

def strip (p i j : Nat) : Plan :=
  let g := plan p i ⟨j,j+1,cap p*pieces p⟩ (cap p) 1
  if p = 3 then ⟨g 896,355,5,7⟩
  else if p = 4 then ⟨g 192,330,40,5⟩ else ⟨g 80,320,55,4⟩

def plans : List Plan := (List.range 10).flatMap fun p =>
  if 3 ≤ p then (List.range p).flatMap fun i =>
    if 0 < i ∧ p.gcd i = 1 then
      ((List.range (cap p - 1)).map fun j => single p i (j+1)) ++
      (List.range (pieces p)).map (strip p i)
    else []
  else []

namespace Plan

def stop (w : Plan) := w.start + max w.count 1 * w.step

def cell (w : Plan) : Nat → Nat → Nat → Nat
  | 0 => entry w.box w.start w.start false
  | 1 => entry w.box w.stop w.stop true
  | i+2 => entry w.box (w.start+i*w.step) (w.start+(i+1)*w.step) false

def cost (w : Plan) : Nat → Nat
  | 0 => 5
  | 1 => 0
  | _+2 => if w.box.p = 3 then 6 else 20

-- The integral is divided by π. The omitted tail starts at cap * π;
-- 49/5 ≤ π² and 4/5 ≤ π²/12. There is no tail on individual pairs.
def margin (w : Plan) (a : Nat) :=
  let g := w.box
  if g.h.lo == g.h.hi then 0 else
    Q*g.p*(5*g.h.den^2-4*(g.h.lo*cap g.p)^2)*w.cost a/(49*cap g.p*g.h.den^2)+1

def row (w : Plan) (a j : Nat) := tally (w.cell a j) w.box.size
def total (w : Plan) (a : Nat) := tally (w.row a) w.box.p
def budget (w : Plan) := bias*w.box.p*w.box.size
def test (w : Plan) (a : Nat) := decide (w.total a+w.margin a < w.budget)
def pass (w : Plan) := (List.range (w.count+2)).all w.test

end Plan

def verify := plans.all Plan.pass

end KimKusner.Exact
