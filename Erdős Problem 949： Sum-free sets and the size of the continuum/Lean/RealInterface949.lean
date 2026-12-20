module

public import Erdos1127.Faithfulness
import all Erdos1127.Faithfulness

/-!
# Ordered-field facts for the interpretation of Erdős problem 949

This module exposes just the three results needed from Chucheng Xiang's
`Erdos1127.Faithfulness`. The original proofs are private to that module.
`Sentence949` uses the older module format, so the `import all` belongs here.
-/

open FirstOrder FirstOrder.Language Erdos1127 Erdos1127.L_ZFC
open scoped FirstOrder

namespace E949.Bridge
public section

theorem field_iff {n : ℕ} (R add mul le zero one : Fin n)
    (v : Empty → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    (isCompleteOrderedFieldF R add mul le zero one).Realize v xs ↔
      IsCompleteOrderedFieldZF (xs R) (xs add) (xs mul) (xs le) (xs zero) (xs one) :=
  zfSet_realize_isCompleteOrderedFieldF R add mul le zero one v xs

theorem field_exists :
    ∃ (R add mul le zero one : ZFSet.{0}),
      IsCompleteOrderedFieldZF R add mul le zero one :=
  exists_real_copy_in_ZFSet

theorem field_add_iso {R add mul le zero one : ZFSet.{0}}
    (h : IsCompleteOrderedFieldZF R add mul le zero one) :
    ∃ φ : R ≃ ℝ, ∀ a b c : R,
      ZFSet.pair (ZFSet.pair a.1 b.1) c.1 ∈ add ↔ φ c = φ a + φ b := by
  obtain ⟨φ, _, _, ha, _, _⟩ := zfSet_completeOrderedField_iso_real h
  exact ⟨φ, ha⟩

end
end E949.Bridge
