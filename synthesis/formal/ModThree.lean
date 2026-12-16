import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ModThree

theorem noTriple :
    ∀ x y z : Fin 3,
       x^2+y^2+z^2+x*y+y*z+x*z = 2 →
       (x+y)*(y+z)*(x+z) ≠ x+y+z := by decide

theorem viete {K : Type} [CommRing K] (x y z t : K) :
    (t-x)*(t-y)*(t-z)*(t+(x+y+z)) =
     t^4-(x^2+y^2+z^2+x*y+x*z+y*z)*t^2+
       (x+y)*(x+z)*(y+z)*t-x*y*z*(x+y+z) := by ring

theorem eliminateSlope (b s k v : ℚ)
    (h : -18*b = 30*s) (g : k = -1536*v-3840*b) :
    k = 6400*s-1536*v := by
  have p : (18 : ℚ) ≠ 0 := by decide
  apply mul_left_cancel₀ p
  calc
    _ = 18*(-1536*v-3840*b) := by rw [g]
    _ = 18*(-1536*v)+3840*(-18*b) := by ring
    _ = _ := by rw [h]; ring

theorem powerFourGap (x p z k : ℤ) (hz : z=(4*x+82)*p-2*(p+6*k)) :
    4 ∣ z := by
  exact ⟨(x+20)*p-3*k,by rw [hz]; ring⟩

end ModThree

namespace ModThree
theorem fourthTriple :
    ∀ x y z : Fin 3,
       x^2+y^2+z^2+x*y+y*z+x*z = 0 →
       (x+y)*(y+z)*(x+z) = 2*(x+y+z) →
       x=0 ∧ y=0 ∧ z=0 := by decide

theorem fourthWeight (w : ℤ) (h : 9 ∣ 96*w+63402) : w % 3 = 2 := by omega

theorem oddSum (s a b : ℤ) (hs : 2 ∣ s) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : (s-2)*a=3*s*b) : False := by
  obtain ⟨c,hc⟩ : ∃ c : ℤ, a = 2*c+1 := ⟨a/2,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d : ℤ, b = 2*d+1 := ⟨b/2,by omega⟩
  obtain ⟨m,hm⟩ := hs
  rw [hc,hd,hm] at h
  have h0 : 2*(m*c-c-m-3*m*d)=1 := by linarith
  omega
end ModThree
