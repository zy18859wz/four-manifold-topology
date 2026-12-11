import SurfaceConcordance.GlueBall

/-! Open half-collars on the retained exteriors and the punctured balls.
Both use the boundary parametrization prescribed by the attaching map. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι X : Type*} [TopologicalSpace X] {D : Disks 4 ι X} (E : Extension D)
    (p : ι → Rim ≃ₜ Rim)
def twist (h : Rim ≃ₜ Rim) : Arm ≃ₜ Arm := h.prodCongr (Homeomorph.refl _)

def shells : Patch.Halves (B:=fun _ => Disk) (fun i x => rim (p i x)) lip where
  c := fun i => inward ∘ twist (p i)
  emb := fun i => inward_open.comp (twist (p i)).isOpenEmbedding
  lip := fun _ _ => inward_lip _

namespace Extension
theorem outside (i) (x : Euc 4) : E.chart i x ∈ D.remains ↔ 1 ≤ ‖x‖ := by
  constructor
  · intro h
    by_contra! hlt
    let y : Disk := ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hlt.le⟩
    exact h (mem_iUnion.mpr ⟨i,y,hlt,(E.agrees i y).symm⟩)
  intro h k
  obtain ⟨j,y,hy,eq⟩ := mem_iUnion.mp k
  have e := (E.agrees j y).trans eq
  by_cases r : j = i
  · subst j
    exact (show ‖y.val‖ < 1 from hy).not_ge ((E.emb i).isEmbedding.injective e ▸ h)
  exact E.disj j i r _ _ e

def arc (i : ι) (x : Arm) : D.remains :=
  ⟨E.chart i (polar growing x), (E.outside i _).mpr (outward_mem.mp ⟨x,rfl⟩)⟩

theorem arc_open (i) : IsOpenEmbedding (E.arc i) := by
  constructor
  · exact (((E.emb i).isEmbedding.comp (polar_emb growing_pos growing_emb)).codRestrict _ _)
  rw [show range (E.arc i) = Subtype.val ⁻¹' range (E.chart i) from ?_]
  · exact (E.emb i).isOpen_range.preimage continuous_subtype_val
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨x,hx⟩
  have hmem : E.chart i x ∈ D.remains := hx.symm ▸ y.property
  obtain ⟨v,rfl⟩ := outward_mem.mpr ((E.outside i x).mp hmem)
  exact ⟨v,Subtype.ext hx⟩

def collar : Patch.Halves (B:=fun _ => D.remains) (D.face p) lip where
  c := fun i => E.arc i ∘ twist (p i)
  emb := fun i => (E.arc_open i).comp (twist (p i)).isOpenEmbedding
  lip := by
    intro i x
    apply Subtype.ext
    change E.chart i (polar growing (lip (p i x))) = _
    rw [outward_lip]
    exact E.agrees i (rim (p i x))

theorem apart : (E.collar p).apart :=
  fun i j h _ _ e => E.disj i j h _ _ (congrArg Subtype.val e)

variable [T2Space X]

def punctured : Set X := (E.restore p).patch.region (shells p)

theorem punctures : (E.punctured p)ᶜ = range fun i => D.e i center := by
  ext x
  constructor
  · intro h
    rcases (E.restore p).covers x with ⟨y,rfl⟩|⟨i,y,rfl⟩
    · exact (h ((E.restore p).patch.mem _ y)).elim
    refine ⟨i,?_⟩
    by_cases hz : y = center
    · subst y; rfl
    obtain ⟨v,rfl⟩ := show y ∈ range inward by rw [inward_range]; exact hz
    obtain ⟨u,rfl⟩ := (twist (p i)).surjective v
    exact (h ((E.restore p).patch.touch (shells p) i u)).elim
  rintro ⟨i,rfl⟩ h
  obtain ⟨v,e⟩ := ((E.restore p).patch.limb_mem (shells p) i center).mp h
  have hmem : center ∈ range inward := ⟨twist (p i) v,e⟩
  rw [inward_range] at hmem
  exact hmem rfl

theorem card [Finite ι] : (E.punctured p)ᶜ.ncard = Nat.card ι := by
  rw [E.punctures]
  exact Set.ncard_range_of_injective (fun i j h => by_contra fun ne => D.disj i j ne _ _ h)

theorem interior (x) (hx : x ∉ E.punctured p) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Nonempty (V ≃ₜ Euc 4) := by
  obtain ⟨i,rfl⟩ := show x ∈ range (fun i => D.e i center) by rw [← E.punctures p]; exact hx
  exact ⟨_,(E.emb i).isOpen_range,⟨_,E.agrees i center⟩,
    ⟨(E.emb i).isEmbedding.toHomeomorph.symm⟩⟩

end Extension
end SurfaceConcordance.Sum.Glue
