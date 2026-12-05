import OMAStatements.S_mo_220169
import Mathlib

namespace OMA.MO220169Proof

open OMA.S_mo_220169

open scoped commutatorElement

lemma comm_mem_left {G : Type*} [Group G] {H : Subgroup G} [hH : H.Normal] {a b : G}
    (ha : a ∈ H) : ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  have h := H.mul_mem ha (hH.conj_mem a⁻¹ (H.inv_mem ha) b)
  simpa [mul_assoc] using h

lemma comm_mem_right {G : Type*} [Group G] {H : Subgroup G} [hH : H.Normal] {a b : G}
    (hb : b ∈ H) : ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (hH.conj_mem b hb a) (H.inv_mem hb)

instance N_normal (i : Fin 3) : (N i).Normal := by
  unfold N
  infer_instance

lemma N_eq (i : Fin 3) : N i = (kill i).ker := by
  apply le_antisymm
  · unfold N
    apply Subgroup.normalClosure_le_normal
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    simp [kill]
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have key : (QuotientGroup.mk' (N i)).comp (kill i) = QuotientGroup.mk' (N i) := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
      split_ifs with hj
      · subst hj
        rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      · rfl
    have h2 := congrArg (fun φ => φ g) key
    simp only [MonoidHom.comp_apply, hg, map_one] at h2
    rw [QuotientGroup.mk'_apply, eq_comm, QuotientGroup.eq_one_iff] at h2
    exact h2

end OMA.MO220169Proof

open scoped commutatorElement in
open OMA.S_mo_220169 OMA.MO220169Proof in
theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  refine ⟨N_eq, ?_⟩
  intro u hu v hv w hw
  have h1 : ⁅v, w⁆ ∈ N 1 := comm_mem_left hv
  have h2 : ⁅v, w⁆ ∈ N 2 := comm_mem_right hw
  exact ⟨⟨comm_mem_left hu, comm_mem_right h1⟩, comm_mem_right h2⟩
