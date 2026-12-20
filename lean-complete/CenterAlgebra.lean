module

public import PowerLift

@[expose] public section
open NumberField
open scoped NumberField
namespace StrongFermat
noncomputable section

variable {R : Type*} [CommRing R]

theorem unramified_identity {r s X Y A B C D : R} (hrs : r*s=1)
    (hA : X-Y*r = A) (hB : X-Y*s = B) (hC : X-Y*r^2 = C) (hD : X-Y*s^2 = D) :
    r^2*(A^2*D-B^2*C) = X*Y*(r-1)^3*(r+1)*(X+Y) := by
  have hb : r*B = r*X-Y := by rw [← hB]; linear_combination -Y*hrs
  have hd : r^2*D = r^2*X-Y := by
    rw [← hD]
    linear_combination -Y*(r*s+1)*hrs
  rw [← hA, ← hC, mul_sub, mul_left_comm (r^2), hd, ← mul_assoc (r^2) (B^2), ← mul_pow, hb]
  ring

theorem ramified_identity {r s X Y A B C D : R} (hrs : r*s=1)
    (hA : X-Y*r = (1-r)*A) (hB : X-Y*s = (1-s)*B)
    (hC : X-Y*r^2 = (1-r^2)*C) (hD : X-Y*s^2 = (1-s^2)*D) :
    (r-1)^3*(r+1)*(A^2*D-B^2*C) =
      2*r^2*(X-Y)^3 - (r-1)^2*(X-Y)*(r^2+4*r+1)*X*Y := by
  have hb : (r-1)*B = r*X-Y := by
    linear_combination -r*hB + (B-Y)*hrs
  have hd : (r^2-1)*D = r^2*X-Y := by
    linear_combination -r^2*hD + (D-Y)*(r*s+1)*hrs
  calc
    _ = ((1-r)*A)^2*((r^2-1)*D) + ((r-1)*B)^2*((1-r^2)*C) := by ring
    _ = _ := by rw [← hA,← hC,hb,hd]; ring

end
end StrongFermat
