import SeedProjection
import OrbitSpan

/-! Recovery of surface-group conjugacy for the two vertical seed words
using their actual two-dart orbit subtrees. -/
namespace EmbeddedSurfaces.VerticalSeed
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower TauCeti SurfaceTree MulAction
open scoped Pointwise
universe u v w
local notation "Z" => Multiplicative ℤ
variable {U : Type v} [Group U] {a k : MarkedGroup.{u}} (f : Horizontal U a)
  (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum k)
noncomputable def half (i : Bool) : (tree (k := k) f C γ).E :=
  if i then lon f C γ kn • ed (k := k) f C γ else ed (k := k) f C γ

theorem target (i : Bool) : (tree (k := k) f C γ).tgt (half f C γ kn i) = mid (k := k) f C γ := by
  cases i
  · rfl
  · change (tree (k := k) f C γ).tgt (lon f C γ kn • ed (k := k) f C γ) = _
    rw [GTree.tgt_smul]; exact mid_fixed ..

theorem local_types (g : amb (k := k) f C γ) (i : Bool) :
    g • (tree (k := k) f C γ).src (half f C γ kn i) ≠ mid (k := k) f C γ := by
  have ht := Segment.endpoint_orbits_disjoint (l f C γ) (j (k := k)) (edge_injective f C γ) (Rim.proj_split k.mark).injective
  cases i
  · exact ht g
  · change g • (tree (k := k) f C γ).src (lon f C γ kn • ed (k := k) f C γ) ≠ _
    rw [GTree.src_smul,← mul_smul]; exact ht _

theorem comm_lattice (g : amb (k := k) f C γ) (hg : g ∈ lattice f C γ) : Commute g (lon f C γ kn) := by
  obtain ⟨⟨n,z⟩,rfl⟩ := hg
  change Commute (L f C γ (l f C γ (n,z))) _
  rw [edge_identification]
  exact ((kn.commutes.zpow_left n.toAdd).prod (Commute.one_right z)).map (J f C γ)

theorem half_stab : let T := tree (k := k) f C γ
    stabilizer (amb (k := k) f C γ) ({T.rev (half f C γ kn false),T.rev (half f C γ kn true)} : Set T.E) = lattice f C γ := by
  let T := tree (k := k) f C γ
  let e := ed (k := k) f C γ
  have hs : stabilizer (amb (k := k) f C γ) (T.rev e) = lattice f C γ := by
    rw [← edge_stab]
    ext g
    simp only [mem_stabilizer_iff,← T.rev_smul,T.rev_injective.eq_iff]
    rfl
  change stabilizer _ ({T.rev e,T.rev (lon f C γ kn • e)} : Set T.E) = _
  rw [T.rev_smul]
  apply Eq.trans (PeripheralEdges.stabilizer_pair _ _ ?_ ?_) hs
  · intro g hg; exact comm_lattice f C γ kn g (hs ▸ hg)
  · rw [hs]
    rintro ⟨⟨n,z⟩,he⟩
    have h := congrArg (projection (k := k) f C γ) he
    change projection f C γ (L f C γ (l f C γ (n,z))) = projection f C γ ((J f C γ (kn.longitude,1)) ^ 2) at h
    rw [edge_identification,map_pow,project_leaf,project_leaf] at h
    change k.mark.meridian ^ n.toAdd = kn.longitude ^ (2:ℕ) at h
    exact kn.independent 2 (by decide) ⟨n.toAdd,by rw [show (2:ℤ) = (2:ℕ) from rfl, zpow_natCast]; exact h⟩

theorem seed_reflects {P : Type w} [Group P] (ρ : P →* amb (k := k) f C γ)
    (central : ∀ s, Commute (ρ s) (μ f C γ))
    (connected : OrbitSpan.movers (tree f C γ) ρ (half f C γ kn) (mid f C γ) = ⊤)
    (projection_zero : ∀ p, ρ p • mid (k := k) f C γ = mid f C γ → projection f C γ (ρ p) = 1)
    (slope : leftElt (k := k) f C γ (w C γ) ∈ ρ.range) (d : P)
    (hyperbolic : (tree f C γ).IsHyperbolic (ρ d))
    (axis : mid f C γ ∈ (tree f C γ).axis (ρ d)) :
    CurveRecovery.reflectsCyclicConjugates ρ d := by
  let T := tree (k := k) f C γ
  let e := ed (k := k) f C γ
  let m := mid (k := k) f C γ
  let darts := half f C γ kn
  have pair := OrbitSpan.outgoing_pair T ρ darts m (target f C γ kn) connected (local_types f C γ kn) (fun p hp i => by
    have h := product_to_edge f C γ hp (projection_zero p hp)
    have fix : ρ p • e = e := mem_stabilizer_iff.mp ((edge_stab f C γ).symm ▸ h)
    cases i
    · exact fix
    · change ρ p • (lon f C γ kn • e) = lon f C γ kn • e
      rw [← mul_smul,(comm_lattice f C γ kn _ h).eq,mul_smul,fix])
  obtain ⟨h,hh⟩ := slope
  apply reflects_of_incident_darts T (OrbitSpan.convex T ρ darts m (target f C γ kn) connected) ⟨m,OrbitSpan.base_vertex ..⟩
    ρ (OrbitSpan.invariant T ρ darts m) (μ f C γ) central d hyperbolic m axis (OrbitSpan.orbit T ρ darts m (local_types f C γ kn)) pair h
  rw [pair,half_stab]
  rintro _ ⟨⟨n,b⟩,rfl⟩
  change L f C γ (a.mark.meridian ^ n.toAdd * f.ι (w C γ) ^ b.toAdd) ∈ _
  rw [map_mul,map_zpow,map_zpow,hh]
  exact Subgroup.mul_mem _ ((le_sup_left : Subgroup.zpowers _ ≤ _ ⊔ Subgroup.zpowers _) (Subgroup.zpow_mem_zpowers _ _)) ((le_sup_right : Subgroup.zpowers _ ≤ Subgroup.zpowers _ ⊔ _) (Subgroup.zpow_mem_zpowers _ _))

theorem even_reflection (x y : U) (hx : x ∉ C) (hy : y ∉ C) :
    CurveRecovery.reflectsCyclicConjugates (even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y) := by
  let T := tree (k := k) f C γ
  let ρ : DoubleEmbedding.Double C →* amb (k := k) f C γ := (even f C γ kn).ι
  let es := half f C γ kn
  have hl (u : U) : ρ (left C.subtype C.subtype u) = leftElt f C γ u := by
    change extension f C γ kn (DoubleEmbedding.embed C (left C.subtype C.subtype u)) = _
    rw [embed_left,extension_base]
  have hr (u : U) : ρ (right C.subtype C.subtype u) = MulAut.conj (lon f C γ kn) (leftElt f C γ u) := by
    change extension f C γ kn (DoubleEmbedding.embed C (right C.subtype C.subtype u)) = _
    rw [embed_right,MulAut.conj_apply,map_mul,map_mul,map_inv,extension_stable,extension_base,MulAut.conj_apply]
  have movers : OrbitSpan.movers T ρ es (mid f C γ) = ⊤ := by
    apply generated_by_vertices
    · rintro _ ⟨u,rfl⟩
      apply OrbitSpan.fixes_endpoint T ρ es _ (target f C γ kn) _ (i := false) (j := false)
      rw [hl]; exact old_fixed f C γ _
    · rintro _ ⟨u,rfl⟩
      apply OrbitSpan.fixes_endpoint T ρ es _ (target f C γ kn) _ (i := true) (j := true)
      rw [hr]
      change (MulAut.conj _ _) • T.src (lon f C γ kn • ed f C γ) = T.src (lon f C γ kn • ed f C γ)
      rw [MulAut.conj_apply,T.src_smul,mul_smul,inv_smul_smul,mul_smul,old_fixed]
  have ax := even_axis f C γ kn x y hx hy
  apply seed_reflects f C γ kn ρ _ movers (fun s _ => even_project f C γ kn s) ⟨_,hl (w C γ)⟩ _ ax.2.1 ax.2.2.1.2
  intro s
  have c := ((even f C γ kn).central s).symm
  change Commute _ (ProductRecognition.coreMeridian _ _ _ _) at c
  have hm : ProductRecognition.coreMeridian a.mark k.mark (h f C γ) (f.central _) = μ f C γ :=
    ConcreteRimStep.meridian_identification a.mark k.mark f.ι (w C γ) (f.central _)
  rwa [hm] at c

set_option maxHeartbeats 800000 in
theorem odd_reflection (W : Subgroup U) (η : Z ≃* W) {k₂ : MarkedGroup.{u}} (kn₂ : KnotDatum k₂) :
    CurveRecovery.reflectsCyclicConjugates (odd f C γ kn W η kn₂).ι HNNExtension.t := by
  let f' := afterFirst f C γ kn
  let V := W.map (incl C)
  let γ' := secondCoordinate C W η
  let T := tree (k := k₂) f' V γ'
  let ρ : OddDouble.Surface C W →* amb (k := k₂) f' V γ' := (odd f C γ kn W η kn₂).ι
  let es := half f' V γ' kn₂
  let M := OrbitSpan.movers T ρ es (mid f' V γ')
  have ho (x : DoubleEmbedding.Double C) : ρ (HNNExtension.of x) = leftElt f' V γ' (DoubleEmbedding.embed C x) := by
    change extension f' V γ' kn₂ (OddDouble.embed C W (HNNExtension.of x)) = _
    rw [OddDouble.embed_base,extension_base]
  have hstable : ρ HNNExtension.t = lon f' V γ' kn₂ * (leftElt f' V γ' (stable C))⁻¹ := by
    rw [show ρ HNNExtension.t = _ from odd_first_word f C γ kn W η kn₂]
    change _ = _ * (L f' V γ' (extension f C γ kn (stable C)))⁻¹
    rw [extension_stable]
  have all : M = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using HNNExtension.induction_on with
    | of x =>
      apply OrbitSpan.fixes_endpoint T ρ es _ (target f' V γ' kn₂) _ (i := false) (j := false)
      rw [ho]; exact old_fixed f' V γ' _
    | t =>
      apply OrbitSpan.fixes_endpoint T ρ es _ (target f' V γ' kn₂) _ (i := false) (j := true)
      rw [hstable]
      change (_ * _) • old (k := k₂) f' V γ' = T.src (lon f' V γ' kn₂ • ed (k := k₂) f' V γ')
      rw [mul_smul,T.src_smul]
      exact congrArg (_ • ·) (inv_smul_eq_iff.mpr (old_fixed f' V γ' _).symm)
    | mul x y hx hy => exact M.mul_mem hx hy
    | inv x hx => exact M.inv_mem hx
  have ax := odd_axis f C γ kn W η kn₂
  have slope : leftElt (k := k₂) f' V γ' (w V γ') ∈ ρ.range := by
    refine ⟨HNNExtension.of (left C.subtype C.subtype (w W η)),?_⟩
    rw [ho,embed_left]
    rfl
  apply seed_reflects f' V γ' kn₂ ρ _ all (odd_project_of_fixed f C γ kn W η kn₂) slope _ ax.2.1 ax.2.2.1.2
  intro s
  have hc := ((odd f C γ kn W η kn₂).central s).symm
  change Commute _ (ProductRecognition.coreMeridian _ _ _ _) at hc
  have hm : ProductRecognition.coreMeridian _ k₂.mark (h f' V γ') (f'.central _) = μ f' V γ' :=
    ConcreteRimStep.meridian_identification _ k₂.mark f'.ι (w V γ') (f'.central _)
  rwa [hm] at hc

end EmbeddedSurfaces.VerticalSeed
