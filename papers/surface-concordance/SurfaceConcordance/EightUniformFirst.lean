import SurfaceConcordance.EightUniformCompare
import SurfaceConcordance.SevenLiftsFirst

/-! Identification of the *fixed* Phase VII character in the first
stabilization. Agreement on the horizontal slice suffices even if the
chosen isomorphism acts nontrivially on the extra circle. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open GraphBuild GraphBuild.Separation GraphBuild.Separation.Rotate GraphBuild.Stabilize
open Band Band.Family CategoryTheory
local notation "Y₀" => N × UnitAddCircle
local notation "y₀" => (baseN,(0:UnitAddCircle))

theorem fixes_character (h : FundamentalGroup Y₀ y₀ →* FundamentalGroup Y₀ y₀)
    (hor : ∀ a,h (FundamentalGroup.map sectionN baseN a) = FundamentalGroup.map sectionN baseN a) :
    productBit.comp h = productBit := by
  let D := detector.comp (FundamentalGroup.map (ContinuousMap.fst : C(Y₀,N)) y₀)
  have horizontal (a : FundamentalGroup N baseN) :
      FundamentalGroup.map sectionN baseN a = GraphBuild.Separation.Rotate.assemble y₀ (a,1) := by
    rw [assemble_loop]
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    rw [show a = FundamentalGroup.fromPath ⟦γ⟧ from End.ext hγ.symm]
    rfl
  have left (a : FundamentalGroup N baseN) (b : FundamentalGroup UnitAddCircle 0) :
      D (GraphBuild.Separation.Rotate.assemble y₀ (a,b)) = detector a :=
    congrArg detector (congrArg Prod.fst ((GraphBuild.Separation.Rotate.assemble y₀).symm_apply_apply (a,b)))
  have kill (b : FundamentalGroup UnitAddCircle 0) : productBit (h (GraphBuild.Separation.Rotate.assemble y₀ (1,b))) = 1 := by
    obtain ⟨u,hu⟩ := detector_surj (DihedralGroup.r 1)
    have commute : GraphBuild.Separation.Rotate.assemble y₀ (1,b) * GraphBuild.Separation.Rotate.assemble y₀ (u,1) =
        GraphBuild.Separation.Rotate.assemble y₀ (u,1) * GraphBuild.Separation.Rotate.assemble y₀ (1,b) := by
      rw [← map_mul,← map_mul]
      simp
    have hh : h (GraphBuild.Separation.Rotate.assemble y₀ (u,1)) = GraphBuild.Separation.Rotate.assemble y₀ (u,1) := by rw [← horizontal,hor]
    have eq := congrArg (D ∘ h) commute
    simp only [Function.comp_apply,map_mul,hh,left u,hu] at eq
    change reflection (D (h (GraphBuild.Separation.Rotate.assemble y₀ (1,b)))) = 1
    generalize D (h (GraphBuild.Separation.Rotate.assemble y₀ (1,b))) = d at eq ⊢
    cases d with
    | r n => rfl
    | sr n =>
      rw [DihedralGroup.sr_mul_r,DihedralGroup.r_mul_sr] at eq
      have e : n + 1 = n - 1 := DihedralGroup.sr.inj eq
      have no : (1:ℤ) = -1 := show (1 : ZMod 0) = -1 from
        add_left_cancel (e.trans (sub_eq_add_neg _ _))
      norm_num at no
  apply MonoidHom.ext
  intro g
  obtain ⟨⟨a,b⟩,rfl⟩ := (GraphBuild.Separation.Rotate.assemble y₀).surjective g
  have v : productBit (GraphBuild.Separation.Rotate.assemble y₀ (1,b)) = 1 := by
    change reflection (D (GraphBuild.Separation.Rotate.assemble y₀ (1,b))) = 1
    rw [left,map_one,map_one]
  have prod : (a,b) = (a,1) * (1,b) := by simp
  rw [prod,map_mul,MonoidHom.comp_apply,map_mul,← horizontal,hor,map_mul,kill,map_mul,v]

theorem first_character {X : Type} [TopologicalSpace X]
    {i : Y₀ → X} (r : C(X,Y₀))
    (ci : ∀ z : Y₀,z.2 ∈ short → ContinuousAt i z)
    (old : ∀ z : Y₀,z.2 ∈ short → r (i z) = z)
    {φ : FundamentalGroup Y₀ y₀ ≃* FundamentalGroup X (i y₀)}
    {δ : FundamentalGroup X (i y₀) →* Bit}
    (loops : CarriesLoops i (univ ×ˢ short) φ.toMonoidHom)
    (ext : δ.comp φ.toMonoidHom = productBit)
    (a : Path y₀ (r (i y₀))) :
    δ = productBit.comp (surfaceHom r (i y₀) a) := by
  let b : Path y₀ (r (i y₀)) := (Path.refl y₀).cast rfl (old y₀ short_arc.2.1)
  let j : C(N,X) := ⟨i ∘ sectionN, continuous_iff_continuousAt.mpr fun z =>
    (ci (sectionN z) short_arc.2.1).comp sectionN.continuous.continuousAt⟩
  have eq : r.comp j = sectionN := ContinuousMap.ext fun z => old (sectionN z) short_arc.2.1
  have h := fixes_character ((surfaceHom r (i y₀) b).comp φ.toMonoidHom) (by
    intro g
    have l := loops.on_map (s:=baseN) (f:=sectionN) (g:=j)
      (by rintro _ ⟨z,rfl⟩; exact ⟨mem_univ _,short_arc.2.1⟩) (fun _ => rfl) g
    refine (congrArg (surfaceHom r (j baseN) b) l).trans ?_
    have ident : FundamentalGroup.mapOfEq j (rfl : j baseN = j baseN) = FundamentalGroup.map j baseN := by
      ext w
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    exact (congrArg (surfaceHom r (j baseN) b) (DFunLike.congr_fun ident.symm g)).trans
      ((through r j baseN rfl sectionN eq b rfl g).trans (DFunLike.congr_fun (map_at_refl _ _) g)))
  have same := homotopic_character productBit (ContinuousMap.Homotopic.refl r) b a
  rw [← same]
  apply MonoidHom.ext
  intro g
  obtain ⟨u,rfl⟩ := φ.surjective g
  exact DFunLike.congr_fun (ext.trans h.symm) u

end SurfaceConcordance.Sum.Glue.Six.History
