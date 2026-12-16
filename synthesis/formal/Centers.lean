import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace MO444983.Wings
noncomputable section

def sq (s t h k : ℝ) := 4*s*t+h-k
def cube (s t h k : ℝ) := 2*s^3+6*s*t^2+3*s*(h+k)+3*t*(h-k)

theorem square_from_gaps (s t h k : ℝ) :
    3*(sq s t h k)^2 = 3*(h-k)^2 + 8*s*(cube s t h k - 2*s^3 - 3*s*(h+k)) := by
  unfold sq cube
  ring

def H (s u v t : ℝ) := u+t^2-v*t+s*v-2*s*t
def K (s u v t : ℝ) := u+t^2-v*t-s*v+2*s*t
def disc (s u v : ℝ) := 4*s^2-4*u+v^2

theorem params (s u v t h k : ℝ) (hs : 0 < s)
    (hx : sq s t h k = 2*s*v) (hy : cube s t h k = 2*s*(s^2+3*u)) :
    h = H s u v t ∧ k = K s u v t := by
  unfold sq at hx
  unfold cube at hy
  unfold H K
  constructor
  · apply mul_left_cancel₀ (show 6*s ≠ 0 by positivity)
    linarith only [hy,congrArg (fun r : ℝ => (3*s-3*t)*r) hx]
  · apply mul_left_cancel₀ (show 6*s ≠ 0 by positivity)
    linarith only [hy,congrArg (fun r : ℝ => (-3*s-3*t)*r) hx]

theorem disc_pos (s u v t a b : ℝ) (hs : 0 < s)
    (ha : H s u v t = a^2) (hb : K s u v t = b^2)
    (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h3 : a+b < 2*s) :
    0 < disc s u v := by
  have h : 4*s^2*disc s u v =
      (2*s-a-b)*(2*s+a+b)*(2*s-a+b)*(2*s+a-b) := by
    calc
      _ = (4*s^2-H s u v t-K s u v t)^2 - 4*H s u v t*K s u v t := by
        unfold disc H K; ring
      _ = _ := by rw [ha,hb]; ring
  have h4 : 0 < 4*s^2*disc s u v := by
    rw [h]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  exact pos_of_mul_pos_right h4 (by positivity)

def fourth (x h : ℝ) := x^4+6*x^2*h+h^2
def fifth (x h : ℝ) := x^5+10*x^3*h+5*x*h^2
def seventh (x h : ℝ) := x^7+21*x^5*h+35*x^3*h^2+7*x*h^3
def P4 (s u v t : ℝ) := fourth (s+t) (H s u v t) - fourth (s-t) (K s u v t)
def P5 (s u v t : ℝ) := fifth (s+t) (H s u v t) + fifth (s-t) (K s u v t)
def P7 (s u v t : ℝ) := seventh (s+t) (H s u v t) + seventh (s-t) (K s u v t)

theorem five (s u v t w : ℝ) :
    P5 s u v t - P5 s u v w = -10*s*disc s u v*(t-w)*(t+w) := by
  unfold P5 fifth H K disc
  ring

theorem four (s u v t : ℝ) :
    P4 s u v t - P4 s u v (-t) = -8*s*t*disc s u v := by
  unfold P4 fourth H K disc
  ring

set_option maxHeartbeats 2000000 in
theorem seven (s u v t : ℝ) :
    P7 s u v t - P7 s u v (-t) = -56*s*t*v*(s-t)*(s+t)*disc s u v := by
  unfold P7 seventh H K disc
  ring

/-- The two centers agree or the two signed lists are swapped. The left
    extra hypothesis applies to measured gaps, the right to U2(full)=0. -/
theorem centers (s u v t w : ℝ) (hs : 0 < s) (hd : 0 < disc s u v)
    (hp : 0 < s+t) (hm : 0 < s-t)
    (h5 : P5 s u v t = P5 s u v w)
    (extra : H s u v t + K s u v t = H s u v w + K s u v w ∨
      P7 s u v t - P7 s u v w = -56*s*v*(P4 s u v t - P4 s u v w)) :
    t = w ∨ (w = -t ∧ H s u v t = K s u v w ∧ K s u v t = H s u v w) := by
  by_cases h : t=w
  · exact Or.inl h
  have hf := five s u v t w
  rw [h5,sub_self] at hf
  have ha := (mul_eq_zero.mp hf.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs.ne') hd.ne') (sub_ne_zero.mpr h))
  have hw : w = -t := by linarith
  subst w
  have ht : t ≠ 0 := by intro he; apply h; linarith
  have hv : v=0 := by
    rcases extra with hx|hx
    · unfold H K at hx
      exact (mul_eq_zero.mp (show t*v=0 by linarith)).resolve_left ht
    · rw [seven,four] at hx
      by_contra hn
      have he : s*t*v*disc s u v*((s-t)*(s+t)+8*s)=0 := by linarith only [hx]
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs.ne' ht) hn) hd.ne')
        (show (s-t)*(s+t)+8*s ≠ 0 by positivity)) he
  right
  refine ⟨rfl,?_,?_⟩ <;> unfold H K <;> rw [hv] <;> ring

#print axioms square_from_gaps
#print axioms params
#print axioms disc_pos
#print axioms five
#print axioms four
#print axioms seven
#print axioms centers
end
end MO444983.Wings
