import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Stair
section
variable {K : Type} [Field K]

theorem oddStep (s y : K) :
    (s+y+1)^4-(s+y-1)^4 = 8*(s+y)^3+8*(s+y) := by ring

def second (s a b : K) := 2*s*a+8*b
def fourth (s a b c d : K) :=
  (s^3+4*s)*a+(12*s^2+16)*b+48*s*c+64*d

theorem firstReflect (s w a b c d : K) :
    2*fourth s a b c d - (s^2+16*w+164)*second s a b =
    16*(b*s^2+(6*c-(2*w+20)*a)*s+8*d-(8*w+80)*b) := by
  unfold fourth second
  ring

theorem pivotExpansion (s a b c d r w : K) :
    (r+1)*(r+2)*(a*s^3+3*b*s^2) + c*s + d -
      3*(r+2)*(s^2+w)*(a*s+b) =
    (r+2)*(r-2)*a*s^3+3*r*(r+2)*b*s^2+
      (c-3*(r+2)*w*a)*s+(d-3*(r+2)*w*b) := by ring

theorem twoAffine (a b c d e f g : K) (x : K) :
    e*(a*x+b)*(c*x+d) - (f*x+g) =
    e*a*c*x^2 + (e*(a*d+b*c)-f)*x + (e*b*d-g) := by ring

def quad (a b c t : K) := a*t^2+b*t+c
def cub (a b c d t : K) := a*t^3+b*t^2+c*t+d
def quart (a b c d t : K) := a*t^4+b*t^2+c*t+d

theorem quadraticRoot (a b c u v : K) (hu : quad a b c u = 0)
    (hv : quad a b c v = 0) (hne : u ≠ v) :
    a*(u+v)+b = 0 := by
  apply (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b)=0 from by
    calc
      _ = quad a b c u - quad a b c v := by unfold quad; ring
      _ = 0 := by rw [hu,hv,sub_zero])).resolve_left (sub_ne_zero.mpr hne)

theorem quadraticThree (a b c u v w : K) (hu : quad a b c u = 0)
    (hv : quad a b c v = 0) (hw : quad a b c w = 0)
    (h : u ≠ v) (i : u ≠ w) (j : v ≠ w) : a=0 := by
  have p := quadraticRoot _ _ _ _ _ hu hv h
  have q := quadraticRoot _ _ _ _ _ hu hw i
  have t : a*(v-w)=0 := by
    calc
      _ = (a*(u+v)+b)-(a*(u+w)+b) := by ring
      _ = 0 := by rw [p,q,sub_zero]
  exact (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr j)

theorem cubicReduce (a b c d u v : K) (hu : cub a b c d u = 0)
    (hv : cub a b c d v = 0) (hne : u ≠ v) :
    quad a (a*u+b) (a*u^2+b*u+c) v=0 := by
  have h : (u-v)*quad a (a*u+b) (a*u^2+b*u+c) v=0 := by
    calc
      _ = cub a b c d u-cub a b c d v := by unfold quad cub; ring
      _ = 0 := by rw [hu,hv,sub_zero]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem cubicFour (a b c d u v w z : K)
    (hu : cub a b c d u=0) (hv : cub a b c d v=0)
    (hw : cub a b c d w=0) (hz : cub a b c d z=0)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) : a=0 := by
  exact quadraticThree _ _ _ _ _ _ (cubicReduce _ _ _ _ _ _ hu hv uv)
    (cubicReduce _ _ _ _ _ _ hu hw uw) (cubicReduce _ _ _ _ _ _ hu hz uz) vw vz wz

theorem quarticReduce (a b c d u v w : K)
    (hu : quart a b c d u=0) (hv : quart a b c d v=0)
    (hw : quart a b c d w=0) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    a*(u^2+v^2+w^2+u*v+u*w+v*w)+b=0 := by
  have root : ∀ y, quart a b c d y=0 → u ≠ y →
      cub a (a*u) (a*u^2+b) (a*u^3+b*u+c) y=0 := by
    intro y hy hne
    have h : (u-y)*cub a (a*u) (a*u^2+b) (a*u^3+b*u+c) y=0 := by
      calc
        _ = quart a b c d u-quart a b c d y := by unfold cub quart; ring
        _ = 0 := by rw [hu,hy,sub_zero]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have e := cubicReduce _ _ _ _ _ _ (root v hv uv) (root w hw uw) vw
  unfold quad at e
  exact (show _ = a*w^2+(a*v+a*u)*w+(a*v^2+a*u*v+(a*u^2+b)) by ring).trans e

theorem quarticFour (a b c d u v w z : K)
    (hu : quart a b c d u=0) (hv : quart a b c d v=0)
    (hw : quart a b c d w=0) (hz : quart a b c d z=0)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) (ha : a ≠ 0) :
    u+v+w+z=0 := by
  have p := quarticReduce _ _ _ _ _ _ _ hu hv hw uv uw vw
  have q := quarticReduce _ _ _ _ _ _ _ hu hv hz uv uz vz
  have h : (a*(w-z))*(u+v+w+z)=0 := by
    calc
      _ = (a*(u^2+v^2+w^2+u*v+u*w+v*w)+b) -
        (a*(u^2+v^2+z^2+u*v+u*z+v*z)+b) := by ring
      _ = 0 := by rw [p,q,sub_zero]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr wz))
end
end Stair
