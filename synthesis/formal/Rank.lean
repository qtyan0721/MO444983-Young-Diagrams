import Std
namespace Rank
theorem decompose (a m h b A B W j k : Int)
    (unit : A*h+B*b = 1+W*j) (rel : h*m-b*a = W*k) :
    a = h*(A*a+B*m)+W*(-j*a-B*k) ∧
    m = b*(A*a+B*m)+W*(-j*m+A*k) := by
  constructor <;> grind

theorem imageId (a m h b c W u v X Z : Int)
    (ha : a=h*c+W*u) (hm : m=b*c+W*v) :
    h*a-Z*X*b*m=(h*h-Z*X*b*b)*c+W*h*u-X*W*Z*b*v := by
  grind

theorem imageLift (h b c X Z : Int) :
    h*(b*c)-b*(h*c)=0 ∧
    h*(h*c)-Z*X*b*(b*c)=(h*h-Z*X*b*b)*c := by
  constructor <;> grind

theorem noRoot (n : Int) : (n^2+6*n+11)%23 ≠ 0 := by
  have small : ∀ x : Fin 23, ((x.val:Int)^2+6*x.val+11)%23 ≠ 0 := by decide
  let x : Fin 23 := ⟨(n%23).toNat, by omega⟩
  have hx : (x.val:Int) = n%23 := by dsimp [x]; omega
  have he := small x
  rw [hx] at he
  have eq : n^2+6*n+11=(n%23)^2+6*(n%23)+11+23*((n/23)*(n+n%23+6)) := by
    have : n = n%23+23*(n/23) := by omega
    grind
  rw [eq]
  omega

theorem lastStep (n y : Int) (h : (n^2+6*n+11-y)%23=0) : y%23 ≠ 0 := by
  have := noRoot n
  omega
#print axioms decompose
#print axioms imageId
#print axioms imageLift
#print axioms noRoot
#print axioms lastStep
end Rank
