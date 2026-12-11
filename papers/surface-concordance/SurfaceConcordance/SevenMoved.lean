import SurfaceConcordance.SevenValue
import SurfaceConcordance.SevenTerminal
import SurfaceConcordance.SevenProduct
import SurfaceConcordance.SevenInterior
import SurfaceConcordance.SevenRotateWitness
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open SmoothInterior CircleCount
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S] {f : C(S,P)}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P} {v : S}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}


variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    {p : ∀ r,R r}
local notation "X₀" => space (𝓡 4) W
local notation "incl" => SmoothInterior.inclusion (𝓡 4) W
local instance interiorCharts : ChartedSpace (Euc 4) X₀ := euclidean (𝓡 4) W
local instance interiorSmooth : IsManifold (𝓡 4) ∞ X₀ := manifold (𝓡 4) W


theorem moved_minimum (wit : SpatialWitness ef Z v t C B disj sm D)
    (os : OrientedAtlas 2 S) (o : InteriorOrientation (𝓡 4) W)
    (asph : HasContractibleCover (P × Ang))
    (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    (j : P × Ang → X₀) (inj : InjOn j (sweepSet f Z))
    (loc : ∀ x ∈ sweepSet f Z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (u : C(S,X₀)) (eu : InteriorEmbedding (𝓡 4) u) (eq : ∀ z, j (zero f z) = u z)
    {Old : Subgroup (FundamentalGroup W (u v).val)}
    (M : Sum.Decomposition W (u v).val (P × Ang) (zero f v) R p Old)
    (loops : CarriesLoops (incl ∘ j) (sweepSet f Z) M.fillOld.into)
    (E : ℕ+ → Patch u) (de : Pairwise fun a b => Disjoint (range (E a).P) (range (E b).P))
    (se : ∀ l, (E l).Smooth)
    (away : ∀ l, v ∉ (E l).active) (carry : ∀ l z, (E l).P z = j ((B l).P z))
    (mem : ∀ L x, member E L de se eu x = j (member B L disj sm (zero_embedding ef) x))
    (L J : Finset ℕ+) :
    let a := member E L de se eu
    let b := member E J de se eu
    interiorMinimum (𝓡 4) a b = ((L ∆ J).card : ℕ∞) ∧
    IsLeast (imageCounts a b) ((L ∆ J).card : ℕ∞) ∧
    (L ≠ J → ∀ ψ : S ≃ₜ S,
      (∀ A : Track a (b.comp (homeoMap ψ)), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=ℝ) a) (zeroSection (E:=ℝ) (b.comp (homeoMap ψ))),
        ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) a)
        (zeroSection (E:=AddCircle (1:ℝ)) (b.comp (homeoMap ψ))), ¬ Function.Injective A.map)) := by
  let i := incl
  let α := M.fillOld.into
  let ε := zero_embedding ef
  let r := member E J de se eu
  let b := constant_access E de J se eu i v away
  let H := baseGroup (i.comp u) v
  obtain ⟨cov⟩ := chart_subgroupCover (𝓡 4) (u v).val H
  obtain ⟨sub,inside,whole⟩ := sweep_contains wit
  have cj (x) (hx : x ∈ sweepSet f Z) := (loc x hx).contMDiffAt.continuousAt
  have ai : Function.Injective α := M.fillOld.into_injective M.inj_old
  have im : α.range = Old := M.fillOld.into_range.trans M.marked
  have heq (z) : (i ∘ j) (zero f z) = (i.comp u) z := congrArg i (eq z)
  have hg : H = (baseGroup (zero f) v).map α := loops.subgroup (g:=i.comp u) sub heq
  have pin : Function.Injective (surfaceHom (i.comp u) v (Path.refl (u v).val)) := by
    erw [loops.surface (g:=i.comp u) sub heq]
    exact ai.comp (Rotate.horizontal_inj pi)
  have subOld : H ≤ Old := by
    rw [hg,← im]
    rintro _ ⟨a,_,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨d,_,inRange,val⟩ := transported_value i (openEmbedding (𝓡 4) W).injective
    j _ cj sub eq inside α ai loops E de se eu carry cov wit
  have oldD (n y) (e : label H y = (d n).val) : y ∈ Old := im ▸ inRange n y e
  have hr : surfaceImage (i.comp r) v b =
      ((baseGroup f v).prod (⊥ : Subgroup (FundamentalGroup Ang 0)) |>.map
        (Rotate.assemble (zero f v)).toMonoidHom).map α := by
    rw [← Rotate.horizontal_range,← hg]
    exact (image_member E de J se eu i v away).symm
  have pg := Rotate.based_injective (g:=i.comp r) b (fun _ => rfl)
    (by rw [← hom_member E de J se eu i v away]; exact pin)
  obtain ⟨ρ,ri,surf,rot,ran⟩ := Rotate.terminal_factor i (member B J disj sm ε)
    (member_injective B disj J sm ε) j _ inj (fun x hx => (cj x hx).continuousWithinAt)
    (whole J) r (fun x => (mem J x).symm) v (y:=zero f v)
    (base_fixed B J J v wit.1 0).symm b (fun _ => rfl) α ai loops (baseGroup f v) hr im
  let h := image_member E de L se eu i v away
  let bL := constant_access E de L se eu i v away
  have pinL : Function.Injective (surfaceHom (i.comp (member E L de se eu)) v bL) := by
    rw [← hom_member E de L se eu i v away]; exact pin
  have subL : surfaceImage (i.comp (member E L de se eu)) v bL ≤ Old := h ▸ subOld
  obtain ⟨m,mk,_⟩ := family_marked E de L J se eu i v away cov
  have mv := ambient_sum (𝓡 4) E de L J se eu v away cov d (val L J)
  have same : (u v).val = (i.comp r) v := congrArg i (base_fixed E J J v away 0).symm
  exact product_minimum_at (𝓡 4) (𝓡 4) asph os o M (remarked cov h)
    (member_embedding E de L se eu) (member_embedding E de J se eu) m hn gen pinL subL
    (transportCoordinates h d) (transport_old h d Old oldD) L J (track E L J de se eu)
    mk mv (baseGroup f v) sn ρ ri same (ran same) pg surf rot (generic E de L J se eu)
    (count E de L J se eu)

end SurfaceConcordance.GraphBuild.Separation
