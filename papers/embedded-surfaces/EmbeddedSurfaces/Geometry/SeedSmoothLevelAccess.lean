import EmbeddedSurfaces.Geometry.RimLocal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-! Access to both sides of a separating embedded band. A path from an end
to the core first hits the closed cutoff band on one of its boundary circles.
If the two ends reached the same boundary circle they could be joined without
meeting the core. The boundary points have any specified angular coordinate. -/
noncomputable section
open Set Function Topology Filter
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Bank
variable {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
variable (C : C(Rim.Annulus,X)) (emb : IsOpenEmbedding C) (d : ℝ)

def closedBand : Set X := C '' (univ ×ˢ Icc (-d) d)
def openBand : Set X := C '' (univ ×ˢ Ioo (-d) d)
def core : Set X := range (fun θ : Circle => C (θ,0))

omit [T2Space X] [PathConnectedSpace X] in
private theorem openSub : openBand C d ⊆ closedBand C d := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)

omit [T2Space X] [PathConnectedSpace X] in
private theorem prepath {x y : X} (p : Path x y) (m : unitInterval)
    (off : ∀ t ≤ m, p t ∉ openBand C d) : JoinedIn (openBand C d)ᶜ x (p m) := by
  let q : Path x (p m) := {
    toFun := fun s => p (s*m)
    continuous_toFun := p.continuous.comp (continuous_id.mul continuous_const)
    source' := by simp
    target' := by simp }
  refine ⟨q,fun t => off _ ?_⟩
  exact mul_le_of_le_one_left m.property.1 t.property.2

include emb in
omit [T2Space X] [PathConnectedSpace X] in
private theorem parallel (z θ : Circle) {a : ℝ} (side : a = -d ∨ a=d) :
    JoinedIn (openBand C d)ᶜ (C (z,a)) (C (θ,a)) := by
  let path := (PathConnectedSpace.somePath z θ).map (C.continuous.comp (continuous_id.prodMk (continuous_const (y:=a))))
  refine ⟨path,fun t h => ?_⟩
  obtain ⟨q,hq,e⟩:=h
  have ha : q.2=a := congrArg Prod.snd (emb.injective e)
  have bound := hq.2
  change -d < q.2 ∧ q.2 < d at bound
  rw [ha] at bound
  rcases side with rfl|rfl
  · exact (lt_irrefl _) bound.1
  · exact (lt_irrefl _) bound.2

include emb in
theorem reach (hd : 0<d) (x : X) (start : x∉closedBand C d) (θ : Circle) :
    JoinedIn (openBand C d)ᶜ x (C (θ,-d)) ∨ JoinedIn (openBand C d)ᶜ x (C (θ,d)) := by
  let p := PathConnectedSpace.somePath x (C (θ,0))
  have closedB : IsClosed (closedBand C d) :=
    ((isCompact_univ (X:=Circle)).prod isCompact_Icc |>.image C.continuous).isClosed
  have openB : IsOpen (openBand C d) := emb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have endIn : p 1∈closedBand C d := ⟨(θ,0),⟨mem_univ _,neg_nonpos.mpr hd.le,hd.le⟩,p.target.symm⟩
  obtain ⟨m,hm⟩ := (closedB.preimage p.continuous).isCompact.exists_isLeast (show (p ⁻¹' closedBand C d).Nonempty from ⟨1,endIn⟩)
  have pos : (0:unitInterval)<m := by
    apply lt_of_le_of_ne (show (0:unitInterval)≤m from m.property.1)
    rintro rfl
    exact start (p.source ▸ hm.1)
  have first : p m∉openBand C d := by
    intro inner
    obtain ⟨a,ham,near⟩ := exists_Ioc_subset_of_mem_nhds ((openB.preimage p.continuous).mem_nhds inner) ⟨0,pos⟩
    obtain ⟨v,hav,hvm⟩ := exists_between ham
    exact hvm.not_ge (hm.2 (openSub C d (near ⟨hav,hvm.le⟩)))
  have approach := prepath C d p m fun t ht => by
    rcases ht.eq_or_lt with e|h
    · exact e ▸ first
    · exact fun inner => h.not_ge (hm.2 (openSub C d inner))
  obtain ⟨q,hq,hit⟩ := hm.1
  have qmem : q.2∈Icc (-d) d := hq.2
  have side : q.2 = -d ∨ q.2=d := by
    by_contra! h
    exact first ⟨q,⟨mem_univ _,lt_of_le_of_ne qmem.1 h.1.symm,lt_of_le_of_ne qmem.2 h.2⟩,hit⟩
  have arrived : JoinedIn (openBand C d)ᶜ x (C (θ,q.2)) := (hit ▸ approach : JoinedIn _ x (C q)).trans (parallel C emb d q.1 θ side)
  rcases side with h|h
  · exact Or.inl (h ▸ arrived)
  · exact Or.inr (h ▸ arrived)

include emb in
/-- One of the two transverse coordinate choices takes the first end to the
entry bank and the opposite exit bank to the second end. Both paths avoid
the interior cutoff region, with the same prescribed angle on each bank. -/
theorem opposite (hd : 0<d) (x y : X) (hx : x∉closedBand C d) (hy : y∉closedBand C d)
    (separates : ¬JoinedIn (core C)ᶜ x y) (θ : Circle) :
    (JoinedIn (openBand C d)ᶜ x (C (θ,-d)) ∧ JoinedIn (openBand C d)ᶜ (C (θ,d)) y) ∨
    (JoinedIn (openBand C d)ᶜ x (C (θ,d)) ∧ JoinedIn (openBand C d)ᶜ (C (θ,-d)) y) := by
  have sub : core C⊆openBand C d := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(z,0),⟨mem_univ _,neg_lt_zero.mpr hd,hd⟩,rfl⟩
  have no {z : X} (a : JoinedIn (openBand C d)ᶜ x z) (b : JoinedIn (openBand C d)ᶜ y z) : False :=
    separates ((a.trans b.symm).mono (compl_subset_compl.mpr sub))
  rcases reach C emb d hd x hx θ with a|a <;> rcases reach C emb d hd y hy θ with b|b
  · exact (no a b).elim
  · exact Or.inl ⟨a,b.symm⟩
  · exact Or.inr ⟨a,b.symm⟩
  · exact (no a b).elim

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Bank
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Bank.opposite
