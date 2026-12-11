import SurfaceConcordance.SevenIndexCover
import SurfaceConcordance.SevenIndexDisk

/-! The kernel statement at a specified marked point of the embedded
copy of a connected double cover. The comparison is made using the
actual projection, with its endpoint equality, on fundamental groups. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology CategoryTheory Geometric
open Sum.Glue.Six (Bit oddBit odd_ne)
open scoped Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E B Z : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Z]
    {π : C(E,B)}

def projectedHom (π : C(E,B)) (ρ : C(Z,B)) (F : C(E,Z)) (comm : ρ.comp F = π) (e : E) :
    FundamentalGroup Z (F e) →* FundamentalGroup B (π e) :=
  FundamentalGroup.mapOfEq ρ (x:=F e) (congrArg (fun p : C(E,B) => p e) comm)

theorem project_refl (ρ : C(Z,B)) (F : C(E,Z)) (e : E) :
    projectedHom (ρ.comp F) ρ F rfl e = FundamentalGroup.map ρ (F e) := by
  ext a
  rw [projectedHom,FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

theorem project_comp (ρ : C(Z,B)) (F : C(E,Z)) (comm : ρ.comp F = π) (e : E) :
    (projectedHom π ρ F comm e).comp (FundamentalGroup.map F e) = FundamentalGroup.map π e := by
  subst π
  rw [project_refl]
  exact MonoidHom.ext fun a => (Qiao.map_comp F ρ e a).symm

namespace Double
variable (D : Double π)

/-- For the orientation cover this is the monodromy definition of w₁.
The target Bit is the multiplicatively written additive group ZMod 2. -/
def character (e : E) : FundamentalGroup B (π e) →* Bit :=
  sheetCharacter π D.covering D.deck (fun x y h => (D.fibers x y).mp h.symm) e

theorem character_even (e : E) (g : FundamentalGroup B (π e)) :
    D.character e g = 1 ↔ D.covering.monodromyPerm (π e) g ⟨e,rfl⟩ = ⟨e,rfl⟩ := by
  let u : π ⁻¹' {π e} := ⟨e,rfl⟩
  change (if D.covering.monodromyPerm (π e) g u = u then (1:Bit) else oddBit) = 1 ↔
    D.covering.monodromyPerm (π e) g u = u
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false odd_ne (by assumption)

theorem character_odd (e : E) (g : FundamentalGroup B (π e)) :
    D.character e g = oddBit ↔
      (D.covering.monodromyPerm (π e) g ⟨e,rfl⟩).val = D.deck e := by
  let u : π ⁻¹' {π e} := ⟨e,rfl⟩
  let v := D.covering.monodromyPerm (π e) g u
  change (if v = u then (1:Bit) else oddBit) = oddBit ↔ v.val = D.deck e
  by_cases h : v = u
  · rw [ite_eq_left h,h]
    exact iff_of_false (Ne.symm odd_ne) (Ne.symm (D.free e))
  rw [ite_eq_right h]
  exact iff_of_true rfl (((D.fibers e v.val).mp (show π v.val = π e from v.property).symm).resolve_left
    fun q => h (Subtype.ext q))

variable [PathConnectedSpace E]

theorem character_kernel (e : E) :
    Function.Surjective (D.character e) ∧
      (FundamentalGroup.map π e).range = (D.character e).ker :=
  sheet_character_kernel π D.covering D.deck D.free
    (fun x => ((D.fibers x _).mpr (.inr rfl)).symm)
    (fun x y h => (D.fibers x y).mp h.symm) e

/-- The projection identifies the image subgroup in the total space
with the sheet kernel downstairs. The statement applies even without
using the embedding property once the factorization is given. -/
theorem embedded_index (ρ : C(Z,B)) (σ : C(B,Z))
    (contract : (ContinuousMap.id Z).Homotopy (σ.comp ρ))
    (sec : ρ.comp σ = ContinuousMap.id B) (F : C(E,Z)) (comm : ρ.comp F = π) (e : E) :
    let p := projectedHom π ρ F comm e
    let H := surfaceImage F e (Path.refl (F e))
    let χ := D.character e
    Function.Bijective p ∧ Function.Injective (FundamentalGroup.map F e) ∧
    H.map p = χ.ker ∧ H = (χ.comp p).ker ∧ H.index = 2 ∧ H.Normal ∧ H ≠ ⊤ := by
  let p := projectedHom π ρ F comm e
  have bij : Function.Bijective p := by
    unfold p
    subst π
    rw [project_refl]
    exact retraction_bijective ρ σ contract sec _
  have h (u) : p (FundamentalGroup.map F e u) = FundamentalGroup.map π e u :=
    DFunLike.congr_fun (project_comp ρ F comm e) u
  have inj : Function.Injective (FundamentalGroup.map F e) := by
    intro a b eq
    apply projected_cover_injective π D.covering e
    rw [← h,← h,eq]
  obtain ⟨onto,im⟩ := D.character_kernel e
  let H := surfaceImage F e (Path.refl (F e))
  have rel : H = (FundamentalGroup.map F e).range := by
    unfold H surfaceImage
    rw [Band.Family.map_at_refl]
  have eq : H.map p = (D.character e).ker := by
    rw [rel,← im]
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,(h u).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨u,rfl⟩,h u⟩
  have ker : H = ((D.character e).comp p).ker := by
    ext z
    change z ∈ H ↔ p z ∈ (D.character e).ker
    rw [← eq]
    exact ⟨fun hz => ⟨z,hz,rfl⟩,by
      rintro ⟨u,hu,he⟩
      exact (bij.1 he) ▸ hu⟩
  have idx : H.index = 2 := by
    rw [ker]
    exact kernel_index _ (onto.comp bij.2)
  refine ⟨bij,inj,eq,ker,idx,?_,?_⟩
  · change H.Normal
    rw [ker]
    infer_instance
  · change H ≠ ⊤
    intro top
    rw [top,Subgroup.index_top] at idx
    contradiction

end Double
end SurfaceConcordance.DiskBundle
