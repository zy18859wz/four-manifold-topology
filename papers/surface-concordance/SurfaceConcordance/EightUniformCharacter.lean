import SurfaceConcordance.EightUniformCanonical
import SurfaceConcordance.SevenLiftsFamily

/-! Character and path transport for the actual pullback. The new side
has a section through each lift of each point, for every new summand. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open GraphBuild.Cyclic
variable {Z W E : Type} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace E]
    {p : C(E,Z)} {c : C(W,Z)}

def fiberIso (p : C(E,Z)) (c : C(W,Z)) (w : W) :
    ↥((forget p c) ⁻¹' {w}) ≃ ↥(p ⁻¹' {c w}) where
  toFun u := ⟨u.val.val.1,u.val.property.trans (congrArg c u.property)⟩
  invFun u := ⟨⟨(u.val,w),u.property⟩,rfl⟩
  left_inv u := Subtype.ext (Subtype.ext (Prod.ext rfl (show w = u.val.val.2 from
    (show u.val.val.2 = w from u.property).symm)))
  right_inv _ := rfl

theorem path_transport (cov : IsCoveringMap p) {w y : W} (a : Path w y)
    (e : ↥((forget p c) ⁻¹' {w})) :
    cov.monodromy (Path.Homotopic.Quotient.mk (a.map c.continuous)) (fiberIso p c w e) =
      fiberIso p c y ((pull_cover p c cov).monodromy (Path.Homotopic.Quotient.mk a) e) := by
  let cq := pull_cover p c cov
  let l := cq.liftPath a e.val (a.source.trans e.property.symm)
  let j : C(Pull p c,E) := ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩
  have proj : (forget p c : Pull p c → W) ∘ l = a := cq.liftPath_lifts _ _ _
  have init : l 0 = e.val := cq.liftPath_zero _ _ _
  apply Subtype.ext
  change _ = j (l 1)
  apply cov.monodromy_eq_apply_one (Γ:=j.comp l)
  · funext t
    exact (l t).property.trans (congrArg c (congrFun proj t))
  · exact congrArg j init

theorem pull_image [PathConnectedSpace E] [PathConnectedSpace (Pull p c)]
    (cov : IsCoveringMap p) {w : W} (e : ↥((forget p c) ⁻¹' {w})) :
    (FundamentalGroup.mapOfEq (forget p c) e.property).range =
      (FundamentalGroup.mapOfEq p (fiberIso p c w e).property).range.comap
        (FundamentalGroup.map c w) := by
  ext g
  rw [Subgroup.mem_comap,← fixed_iff _ (pull_cover p c cov) e,
    ← fixed_iff _ cov (fiberIso p c w e)]
  obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [show g = FundamentalGroup.fromPath ⟦a⟧ from CategoryTheory.End.ext ha.symm]
  exact ((fiberIso p c w).injective.eq_iff.symm).trans
    (iff_of_eq (congrArg (fun t => t = fiberIso p c w e) (path_transport cov a e).symm))

theorem access_image {e f : E} {z t : Z} (u : p e = z) (v : p f = t) (b : Path e f) :
    (FundamentalGroup.mapOfEq p v).range =
      (FundamentalGroup.mapOfEq p u).range.comap
        (accessHom ((b.map p.continuous).cast u.symm v.symm)) := by
  subst z t
  have eq (x : E) : FundamentalGroup.mapOfEq p (rfl : p x = p x) = FundamentalGroup.map p x := by
    apply MonoidHom.ext
    intro g
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [eq,eq]
  ext g
  change g ∈ (FundamentalGroup.map p f).range ↔
    accessHom (b.map p.continuous) g ∈ (FundamentalGroup.map p e).range
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨accessHom b x,map_rebaseLoop p b x⟩
  · rintro ⟨x,h⟩
    refine ⟨accessHom b.symm x,?_⟩
    change FundamentalGroup.map p f (rebaseLoop b.symm x) = _
    rw [map_rebaseLoop,h]
    change accessHom (b.map p.continuous).symm (accessHom (b.map p.continuous) g) = g
    simpa only [Path.symm_symm] using access_symm (b.map p.continuous).symm g

/-- At an arbitrary basepoint use an access path upstairs. Neither the
old distinguished point nor its path is required to avoid the balls. -/
theorem pull_character [PathConnectedSpace E] [PathConnectedSpace (Pull p c)]
    (cov : IsCoveringMap p) {z : Z} {t : E} (over : p t = z)
    {χ : FundamentalGroup Z z →* Bit} (im : (FundamentalGroup.mapOfEq p over).range = χ.ker)
    {w : W} (e : ↥((forget p c) ⁻¹' {w})) :
    ∃ a : Path z (c w), (FundamentalGroup.mapOfEq (forget p c) e.property).range =
      ((χ.comp (accessHom a)).comp (FundamentalGroup.map c w)).ker := by
  let v := fiberIso p c w e
  let b := PathConnectedSpace.somePath t v.val
  refine ⟨(b.map p.continuous).cast over.symm v.property.symm,?_⟩
  rw [pull_image cov e,access_image over v.property b,im]
  rfl

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim ≃ₜ Rim}
    {G : Step W D T ψ} {r : C(W,X)} {q : C(X,Z)}

/-- The new punctured summand has trivial monodromy, even if its
fundamental group contains torsion. A global section through each
specified point is exhibited on the whole closed side. -/
theorem new_section (cov : IsCoveringMap p) (hr : Pinches G r) (x : T.remains)
    (e : Pull p (q.comp r)) (he : forget p (q.comp r) e = G.limb () x) :
    ∃ L : C(T.remains,Pull p (q.comp r)), L x = e ∧
      ∀ y,forget p (q.comp r) (L y) = G.limb () y := by
  letI : ContractibleSpace Disk :=
    (convex_closedBall (0 : Euc 4) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  letI : LocallyPathConnectedSpace Disk := (convex_closedBall (0 : Euc 4) 1).locallyPathConnectedSpace
  obtain ⟨d,hd⟩ := hr.2
  have l : p e.val.1 = q (D.e () (d x)) :=
    e.property.trans (congrArg q ((congrArg r he).trans (hd x)))
  obtain ⟨s,ini,proj⟩ := (cov.existsUnique_continuousMap_lifts
    (q.comp (D.e ())) (d x) e.val.1 l).exists
  let j : C(T.remains,W) := ⟨G.limb (),(G.right ()).continuous⟩
  let L := carry p (q.comp r) (s.comp d) j
    (fun y => (congrFun proj (d y)).trans (congrArg q (hd y).symm))
  exact ⟨L,Subtype.ext (Prod.ext ini he.symm),fun _ => rfl⟩

theorem new_monodromy (cov : IsCoveringMap p) (hr : Pinches G r) {x : T.remains}
    (a : Path x x) (e : ↥((forget p (q.comp r)) ⁻¹' {G.limb () x})) :
    (pull_cover p (q.comp r) cov).monodromy
      (Path.Homotopic.Quotient.mk (a.map (G.right ()).continuous)) e = e := by
  obtain ⟨s,ini,proj⟩ := new_section cov hr x e.val e.property
  apply Subtype.ext
  refine ((pull_cover p (q.comp r) cov).monodromy_eq_apply_one (Γ:=s.comp a.toContinuousMap)
    (γ:=a.map (G.right ()).continuous) (e:=e) ?_ ?_).trans ?_
  · exact funext fun t => proj _
  · exact (congrArg s a.source).trans ini
  · exact (congrArg s a.target).trans ini

end
end SurfaceConcordance.Sum.Glue.Six.History
