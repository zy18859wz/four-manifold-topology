import SurfaceConcordance.SevenIndexActual
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

namespace Double
variable (D : Double π)

/-- Actual product charts from a local sheet of the double cover. Their
changes on each fibre are the identity or (x,y) ↦ (-x,y). -/
theorem local_disk [T2Space E] (b : B) :
    ∃ (V : Set B) (s : C(V,E)), b ∈ V ∧ IsOpen V ∧ (∀ v, π (s v) = v.val) ∧
      IsOpenEmbedding (fun z : ↥V × Disk => D.q (s z.1,z.2)) ∧
      range (fun z : ↥V × Disk => D.q (s z.1,z.2)) = D.projection ⁻¹' V ∧
      ∀ (x : V) (e : E), π e = x.val →
        (∀ t : Disk,D.q (e,t) = D.q (s x,t)) ∨
        (∀ t : Disk,D.q (e,t) = D.q (s x,reflect t)) := by
  obtain ⟨a,rfl⟩ := D.onto b
  let h := D.covering.isLocalHomeomorph
  let j := h.localInverseAt a
  let s : C(j.source,E) := ⟨_,j.isOpenEmbedding_restrict.continuous⟩
  have eq (x : j.source) : π (s x) = x.val := h.apply_localInverseAt_of_mem x.property
  have change (x : j.source) (e : E) (p : π e = x.val) :
      (∀ t : Disk,D.q (e,t) = D.q (s x,t)) ∨
      (∀ t : Disk,D.q (e,t) = D.q (s x,reflect t)) := by
    rcases (D.fibers e (s x)).mp (p.trans (eq x).symm) with k|k
    · exact .inl fun t => (D.eq _ _).mpr (.inl (Prod.ext k rfl))
    · exact .inr fun t => (D.eq _ _).mpr (.inr (Prod.ext k rfl))
  refine ⟨j.source,s,h.apply_self_mem_localInverseAt_source,j.open_source,eq,?_,?_,change⟩
  · have emb : IsOpenEmbedding (Prod.map s (id : Disk → Disk)) :=
      j.isOpenEmbedding_restrict.prodMap IsOpenEmbedding.id
    apply (D.cov.isLocalHomeomorph.comp emb.isLocalHomeomorph).isOpenEmbedding_of_injective
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have same : x = y := Subtype.ext (((eq x).symm.trans (congrArg D.projection e)).trans (eq y))
    subst y
    rcases (D.eq (s x,u) (s x,v)).mp e with g|g
    · exact Prod.ext rfl (congrArg Prod.snd g).symm
    · exact False.elim (D.free _ (congrArg Prod.fst g).symm)
  · ext y
    constructor
    · rintro ⟨⟨x,t⟩,rfl⟩
      change π (s x) ∈ j.source
      rw [eq]
      exact x.property
    · obtain ⟨⟨e,t⟩,rfl⟩ := D.surj y
      intro he
      let x : j.source := ⟨π e,he⟩
      rcases change x e rfl with a|a
      · exact ⟨(x,t),(a t).symm⟩
      · exact ⟨(x,reflect t),(a t).symm⟩

end Double
end SurfaceConcordance.DiskBundle

