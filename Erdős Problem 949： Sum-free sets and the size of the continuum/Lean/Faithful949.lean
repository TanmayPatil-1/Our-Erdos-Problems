/-
The real-number statement below is from the Formal Conjectures Authors (2025),
Apache-2.0, FormalConjectures/ErdosProblems/949.lean at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/
import RealInterface949
import Sentence949
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Faithfulness of the sentence for Erdős problem 949

We interpret Ziyu Neroli's `sentence949` on Mathlib's `ZFSet`. Chucheng Xiang's
ordered-field results supply a copy of the reals and an additive isomorphism
for every such copy. Separation codes arbitrary subsets of the reals. The
cardinality comparison uses the actual bijection on the represented subsets.
-/

open FirstOrder FirstOrder.Language Erdos1127 Erdos1127.L_ZFC
open scoped Cardinal FirstOrder Pointwise

namespace E949.Bridge

/-- The real-number statement, in the notation of Formal Conjectures. -/
def Real949 : Prop :=
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) → ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- Both summands range over all of A, including the case x = y. -/
def Avoid (add A S : ZFSet.{0}) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ S, ZFSet.pair (ZFSet.pair x y) z ∉ add

/-- Direct interpretation of the set quantifiers inside one field. -/
def Question (R add : ZFSet.{0}) : Prop :=
  ∀ S : ZFSet.{0}, (S ⊆ R ∧ Avoid add S S) →
    ∃ A : ZFSet.{0}, ((A ⊆ R ∧ A.card = R.card) ∧ (∀ x ∈ A, x ∉ S)) ∧ Avoid add A S

theorem problem_iff_question {n : ℕ} (R add : Fin n) (v : Empty → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    (problemF R add).Realize v xs ↔ Question (xs R) (xs add) := by
  simp only [problemF, goodSetF, avoidSumF, Question, Avoid, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_subF, realize_ballF, realize_memF,
    zfSet_realize_cardEqF, zfSet_realize_binOpAppF, z0, z1, z2, Fin.snoc_last,
    Fin.snoc_castSucc, zfSet_mem_iff]
  exact Iff.rfl

theorem sentence_iff_fields :
    (ZFSet.{0} ⊨ sentence949) ↔ ∀ R add mul le zero one : ZFSet.{0},
      IsCompleteOrderedFieldZF R add mul le zero one → Question R add := by
  simp only [sentence949, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, field_iff, problem_iff_question, z0, z1, z2, z3, z4, z5,
    Fin.snoc_last, Fin.snoc_castSucc]

variable {R add X Y : ZFSet.{0}} {φ : R ≃ ℝ} {A S : Set ℝ}

/-- Membership matching, with an explicit domain check for each coded set. -/
structure Represents (φ : R ≃ ℝ) (X : ZFSet.{0}) (A : Set ℝ) : Prop where
  sub : X ⊆ R
  mem : ∀ x : R, x.val ∈ X ↔ φ x ∈ A

theorem encode (φ : R ≃ ℝ) (A : Set ℝ) : ∃ X, Represents φ X A := by
  refine ⟨R.sep (fun x => ∃ h : x ∈ R, φ ⟨x, h⟩ ∈ A), ?_, ?_⟩
  · intro x hx
    exact (ZFSet.mem_sep.mp hx).1
  · intro x
    rw [ZFSet.mem_sep]
    exact ⟨fun h => h.2.choose_spec, fun h => ⟨x.property, x.property, h⟩⟩

theorem decode (φ : R ≃ ℝ) (hs : X ⊆ R) : ∃ A, Represents φ X A := by
  refine ⟨{a | (φ.symm a).val ∈ X}, hs, ?_⟩
  intro x
  simp

theorem Represents.card (h : Represents φ X A) : X.card = #A := by
  let f : X → A := fun x => ⟨φ ⟨x.val, h.sub x.property⟩,
    (h.mem ⟨x.val, h.sub x.property⟩).mp x.property⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : R => z.val) (φ.injective (congrArg Subtype.val he)))
  have hs : Function.Surjective f := by
    intro a
    have hx := (h.mem (φ.symm a.val)).mpr (by simp)
    exact ⟨⟨_, hx⟩, Subtype.ext (φ.apply_symm_apply a.val)⟩
  exact Cardinal.mk_congr ((equivShrink.{0} X).symm.trans (Equiv.ofBijective f ⟨hi, hs⟩))

theorem carrier_card (φ : R ≃ ℝ) : R.card = 𝔠 :=
  (Cardinal.mk_congr ((equivShrink.{0} R).symm.trans φ)).trans Cardinal.mk_real

theorem disjoint_iff (hA : Represents φ X A) (hS : Represents φ Y S) :
    (∀ x ∈ X, x ∉ Y) ↔ A ⊆ Sᶜ := by
  constructor
  · intro h a ha hs
    exact h _ ((hA.mem (φ.symm a)).mpr (by simpa using ha))
      ((hS.mem (φ.symm a)).mpr (by simpa using hs))
  · intro h x hx hy
    apply h ((hA.mem ⟨x, hA.sub hx⟩).mp hx)
    exact (hS.mem ⟨x, hA.sub hx⟩).mp hy

theorem avoid_iff (hop : ∀ a b c : R,
    ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ add ↔ φ c = φ a + φ b)
    (hA : Represents φ X A) (hS : Represents φ Y S) :
    Avoid add X Y ↔ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  constructor
  · intro h a ha b hb hab
    apply h _ ((hA.mem (φ.symm a)).mpr (by simpa using ha))
      _ ((hA.mem (φ.symm b)).mpr (by simpa using hb))
      _ ((hS.mem (φ.symm (a + b))).mpr (by simpa using hab))
    exact (hop (φ.symm a) (φ.symm b) (φ.symm (a + b))).mpr (by simp)
  · intro h x hx y hy z hz he
    have hxy := h _ ((hA.mem ⟨x, hA.sub hx⟩).mp hx) _ ((hA.mem ⟨y, hA.sub hy⟩).mp hy)
    have hmem := (hS.mem ⟨z, hS.sub hz⟩).mp hz
    rw [(hop ⟨x, hA.sub hx⟩ ⟨y, hA.sub hy⟩ ⟨z, hS.sub hz⟩).mp he] at hmem
    exact hxy hmem

/-- Every individual coded copy of the real field gives the same question. -/
theorem question_iff_real {mul le zero one : ZFSet.{0}}
    (hf : IsCompleteOrderedFieldZF R add mul le zero one) :
    Question R add ↔ Real949 := by
  obtain ⟨φ, hop⟩ := field_add_iso hf
  constructor
  · intro h S hs
    obtain ⟨Y, hy⟩ := encode φ S
    obtain ⟨X, ⟨⟨hxr, he⟩, hd⟩, ha⟩ := h Y ⟨hy.sub, (avoid_iff hop hy hy).mpr hs⟩
    obtain ⟨A, hx⟩ := decode φ hxr
    exact ⟨A, (disjoint_iff hx hy).mp hd, hx.card.symm.trans (he.trans (carrier_card φ)),
      Set.add_subset_iff.mpr ((avoid_iff hop hx hy).mp ha)⟩
  · rintro h Y ⟨hyr, hs⟩
    obtain ⟨S, hy⟩ := decode φ hyr
    obtain ⟨A, hd, he, ha⟩ := h S ((avoid_iff hop hy hy).mp hs)
    obtain ⟨X, hx⟩ := encode φ A
    exact ⟨X, ⟨⟨hx.sub, hx.card.trans (he.trans (carrier_card φ).symm)⟩,
      (disjoint_iff hx hy).mpr hd⟩, (avoid_iff hop hx hy).mpr (Set.add_subset_iff.mp ha)⟩

/-- Interpretation of the first-order sentence in the standard set universe.
Other models of ZFC interpret the quantifiers over their own sets and fields. -/
theorem sentence949_faithful : (ZFSet.{0} ⊨ sentence949) ↔ Real949 := by
  rw [sentence_iff_fields]
  constructor
  · intro h
    obtain ⟨R, add, mul, le, zero, one, hf⟩ := field_exists
    exact (question_iff_real hf).mp (h R add mul le zero one hf)
  · intro h _ _ _ _ _ _ hf
    exact (question_iff_real hf).mpr h

end E949.Bridge
#print axioms E949.Bridge.sentence949_faithful
