module

/-! A second, executable certificate using only Lean's unbounded integers. An
invalid reciprocal prevents the entire enclosing sum from certifying a sign.
The real interpretation and the soundness proofs are in separate modules. -/

@[expose] public section
namespace KimKusner.Compute

structure I where
  lo : Int
  hi : Int
  ok : Bool := true

def Q : Int := 67108864
def pi : I := ⟨210828714,210828715,true⟩

namespace I
def point (n : Int) : I := ⟨n*Q,n*Q,true⟩
instance (n : Nat) : OfNat I n := ⟨point n⟩
instance : Add I := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi,x.ok && y.ok⟩⟩
instance : Sub I := ⟨fun x y => ⟨x.lo-y.hi,x.hi-y.lo,x.ok && y.ok⟩⟩

def mul (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / Q, -(-max (max a b) (max c d) / Q), x.ok && y.ok⟩

instance : Mul I := ⟨mul⟩
def sq (x : I) : I := { x*x with lo := max 0 (x*x).lo }
def inv (x : I) : I := ⟨Q*Q / x.hi,-(-(Q*Q) / x.lo),x.ok && decide (0 < x.lo)⟩
instance : Div I := ⟨fun x y => x*y.inv⟩

def span (i j n : Nat) : I :=
  ⟨(i:Int)*Q/n,-(-((j:Int)*Q)/n),decide (0 < n)⟩
def frac (i n : Nat) : I := span i i n
def neg (x : I) : Bool := x.ok && decide (x.hi < 0)
end I

open I

def step (y : I) (n : Nat) (t : I) : I := 1-y/point n*t

def series (x : I) : I :=
  let f := step x.sq
  f 30 (f 56 (f 90 (f 132 (f 182 (f 240 (f 306 ⟨0,Q,true⟩))))))

def half (x : I) : I := x.sq/2
def small (x : I) : I := half x*(1-half x*series x/6)

/-- Enclose `1 - cos (π * t)` after reducing by an integer multiple of π. -/
def C (t : I) : I :=
  let j := (t.lo+Q/2)/Q
  let u := small (pi*(t-point j))
  let v := if j % 2 = 0 then u else 2-u
  ⟨max 0 v.lo,min (2*Q) v.hi,v.ok⟩

def E (h z : I) : I := h.sq*series (h*z)/6

structure Cell where
  u : I
  v : I
  w : I
  diff : I
  scaled : I
  s : I
  center : Bool

def cell (p : Nat) (h l t : I) (j : Nat) : Cell :=
  let z := pi*t
  let s := half z
  let e := E h z
  let u := 1-s*e
  if j = 0 ∧ t.hi ≤ Q/2 then
    let f := E 1 z
    let g := E l z
    ⟨u,1-s*f,1-s*g,f-e,g-e,s,true⟩
  else
    let v := C (t+frac (2*j) p)
    let w := C (l*t+frac (2*(p/2)*j) p)
    ⟨s*u,v,w,s*u-v,0,0,false⟩

def slope (b : I) (c : Cell) : I := c.diff*((1-b)*c.u+b*c.v).inv.sq

def quad (b m L : I) (c : Cell) : I :=
  let a := 1-b
  let M := m*a*b
  let r := (a*c.u+b*c.v).inv
  if c.center then
    let w := L*c.s*c.w
    (4-w)*M*c.s*(c.diff*r).sq*r + L*(c.scaled-b*c.diff+m*c.w*c.u*c.v*r)*r.sq
  else
    ((4-c.w)*M*(c.diff*r).sq+L)*r + c.w*(m*c.u*c.v*r-1)*r.sq

def poly (y : I) : Nat → I
  | 1 => 1
  | 2 => 2*(2-y)
  | 3 => (1+2*(1-y)).sq
  | 4 => 4*(1-y).sq*(2*(2-y))
  | 5 => (4*(1-y).sq+2*(1-y)-1).sq
  | 6 => 2*(2-y)*(4*(1-y).sq-1).sq
  | _ => 0

def hat (y : I) : Nat → I
  | 0 | 1 => 0
  | i+2 =>
    if y.lo > Q/4 then (poly y (i+2)-(point (i+2:Nat)).sq)/y
    else 2*hat y (i+1)-hat y i-2*poly y (i+1)

def mixed (b y : I) : I :=
  let B := 9*b/(16-7*b)
  let A := 1-B
  let L := 9+7*B
  let d := (A*poly y 3+B*poly y 4).inv
  let f := A*hat y 3+B*hat y 4
  let R := y*(10*y.sq-30*y+21)/4
  let u := 9*B/32*(f-L*hat y 1)+729*A/512*(4*f-L*hat y 2)+
    25*B/32*(25*f-L*hat y 5)+25*A/512*(36*f-L*hat y 6)
  (u+4*L*A*B*y*R.sq*d)*d.sq

def table {α : Type} (p N : Nat) (f : Nat → Nat → α) : List (List α) :=
  (List.range p).map fun j => (List.range N).map (f j)

def sum {α : Type} (xs : List (List α)) (f : α → I) : I :=
  xs.foldl (fun s row => row.foldl (fun v x => v + f x) s) 0

def test {α : Type} (xs : List (List α)) (width extra : I) (f : α → I) : Bool :=
  (sum xs f * width + extra).neg

def strip (lo step n : Nat) (f : I → Bool) : Bool :=
  (List.range n).all fun j => f (span (lo+j*step) (lo+(j+1)*step) 1000)

def exceptional : Bool :=
  let h := frac 3 4
  let l := (0-frac 2 4)
  let T := frac 4 3
  let N := 1366
  let xs := table 3 N (fun j i => cell 3 h l (T*span i (i+1) N) j)
  let w := pi*T/point N
  let ys := table 1 32768 (fun _ i => C (span i (i+1) 32768))
  test xs w 0 (slope (frac 440 1000)) &&
  test xs w 0 (fun c => 0-slope (frac 450 1000) c) &&
  strip 440 1 10 (fun b => test ys (pi/32768) 0 (mixed b))

def rest (p : Nat) (h : I) : I :=
  let R := 8*pi
  let x := 2*point p/R*(1-(h*R).sq/12)
  ⟨min 0 x.lo,max 0 x.hi,x.ok⟩

def checkQuad (xs : List (List Cell)) (w rem h l b : I) : Bool :=
  let a := 1-b
  let m := a+b*h.sq
  let err := rem*(m*(4*b+2/(a*64))/a.sq+l.sq/a)
  test xs w err (quad b m l.sq)

def mode (p i : Nat) : Int :=
  let v := (p/2*i)%p
  if p = 3 ∨ 2*v > p then (v:Int)-p else v

def standard (p i : Nat) (h T rem : I) : Bool :=
  let l := h*point (mode p i)/point p
  let N := (T.hi*(if p = 3 then 1024 else 256)/Q).toNat + 1
  let xs := table p N (fun j s => cell p h l (T*span s (s+1) N) j)
  let w := pi*T/point N
  let left := frac 360 1000
  let upper := fun u => test xs w 0 (fun c => 0-slope (frac u 1000) c)
  let f := checkQuad xs w rem h l
  test xs w (rem/(1-left).sq) (slope left) &&
  if p = 3 then upper 460 && strip 360 2 50 f
  else upper 550 && strip 360 10 19 f

def residue (p i : Nat) : Bool :=
  let n := if p = 3 then 16 else 4
  ((List.range 8).all fun j =>
    let q := i+p*j
    if j = 0 ∨ (p = 3 ∧ q = 4) then true
    else standard p i (frac p q) (frac q p) 0) &&
  (List.range n).all fun j =>
    let h := span j (j+1) (8*n)
    standard p i h 8 (rest p h)

def checkP (p : Nat) : Bool :=
  (List.range p).all fun i => if 0 < i ∧ p.gcd i = 1 then residue p i else true

def verify : Bool := exceptional && (List.range 10).all fun p => if 3 ≤ p then checkP p else true

end KimKusner.Compute
