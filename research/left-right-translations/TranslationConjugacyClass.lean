import Target
import Mathlib

namespace CharacteristicQuotient

variable {S : Type*} [Group S]

private theorem size_times_centralizer_le {I : Type*} [Finite I] [Finite S]
    (a : S) (values : I → S) (valuesInj : Function.Injective values)
    (conjugate : ∀ i, ∃ g : S, MulAut.conj g a = values i) :
    Nat.card I * Nat.card (Subgroup.centralizer ({a} : Set S)) ≤ Nat.card S := by
  classical
  choose witness specifies using conjugate
  let lift (p : I × Subgroup.centralizer ({a} : Set S)) : S := witness p.1 * p.2.val
  have liftConj (p : I × Subgroup.centralizer ({a} : Set S)) :
      MulAut.conj (lift p) a = values p.1 := by
    have commute : a * p.2.val = p.2.val * a :=
      Subgroup.mem_centralizer_iff.mp p.2.property a (Set.mem_singleton a)
    have fixed : MulAut.conj p.2.val a = a := by
      rw [MulAut.conj_apply, ← commute, mul_assoc, mul_inv_cancel, mul_one]
    change MulAut.conj (witness p.1 * p.2.val) a = _
    rw [map_mul, MulAut.mul_apply, fixed, specifies]
  have injective : Function.Injective lift := by
    intro p q same
    have first : p.1 = q.1 := valuesInj (by rw [← liftConj, same, liftConj])
    have second : p.2 = q.2 := by
      apply Subtype.ext
      change witness p.1 * p.2.val = witness q.1 * q.2.val at same
      rw [first] at same
      exact mul_left_cancel same
    exact Prod.ext first second
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective lift injective

/-- Inner left and right translations put the complementary double coset inside a single class. -/
theorem double_coset_conjugate
    (H : Subgroup S) (a : S) (left right : H →* MulAut S)
    (leftFix : ∀ b h : H, left b h.val = h.val)
    (leftMove : ∀ b : H, left b a = b.val⁻¹ * a)
    (rightMove : ∀ b : H, right b a = a * b.val)
    (leftInner : ∀ b : H, ∃ c : S, MulAut.conj c = left b)
    (rightInner : ∀ b : H, ∃ c : S, MulAut.conj c = right b)
    (p : H × H) : ∃ c : S, MulAut.conj c a = p.1.val * a * p.2.val := by
  obtain ⟨c, hc⟩ := leftInner p.1⁻¹
  obtain ⟨d, hd⟩ := rightInner p.2
  refine ⟨c * d, ?_⟩
  rw [map_mul, hc, hd, MulAut.mul_apply, rightMove, map_mul, leftMove, leftFix]
  simp

/-- When the double-coset representatives are unique, the full centralizer multiplies
the resulting lower bound for the order of the ambient group. -/
theorem double_coset_mul_centralizer_bound [Finite S]
    (H : Subgroup S) (a : S) (left right : H →* MulAut S)
    (leftFix : ∀ b h : H, left b h.val = h.val)
    (leftMove : ∀ b : H, left b a = b.val⁻¹ * a)
    (rightMove : ∀ b : H, right b a = a * b.val)
    (leftInner : ∀ b : H, ∃ c : S, MulAut.conj c = left b)
    (rightInner : ∀ b : H, ∃ c : S, MulAut.conj c = right b)
    (unique : Function.Injective fun p : H × H => p.1.val * a * p.2.val) :
    Nat.card H ^ 2 * Nat.card (Subgroup.centralizer ({a} : Set S)) ≤ Nat.card S := by
  have bound := size_times_centralizer_le a _ unique
    (double_coset_conjugate H a left right leftFix leftMove rightMove leftInner rightInner)
  simpa only [Nat.card_prod, pow_two] using bound

end CharacteristicQuotient

#print axioms CharacteristicQuotient.double_coset_conjugate
#print axioms CharacteristicQuotient.double_coset_mul_centralizer_bound
