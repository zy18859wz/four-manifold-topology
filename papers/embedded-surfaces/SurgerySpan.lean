import TreeStage
import HNNInvariants

/-! The actual two-dart image in the Bass–Serre tree of the surgery
pushout. The cut incidence uses the inverse stable letter, so that the
selected positive boundary fixes the base midpoint in the product vertex. -/
namespace EmbeddedSurfaces.SurgerySpan
open Alexander HNNLongitude TauCeti SurfaceTree MulAction
open scoped Pointwise
universe u v w
variable {P : Type v} [Group P] {G K : Type u} [Group G] [Group K] {R : Type w} [Group R]

/-- The groups, the cut presentation, a normalized injective old push-off,
and the signed peripheral knot datum of §8. No tree hypotheses are included. -/
structure Data (P : Type v) [Group P] (R : Type w) [Group R]
    (G K : Type u) [Group G] [Group K] where
  cut : Cut R
  pres : P ≃* cut.extension
  a : Marking G
  b : Marking K
  ρ : P →* G
  faithful : Function.Injective ρ
  central : ∀ p, Commute a.meridian (ρ p)
  zero : ∀ p, a.character (ρ p) = 1
  infinite : Function.Injective (fun n : ℤ => curve cut pres ^ n)
  ℓ : K
  ε : ℤˣ
  peripheral : Commute b.meridian ℓ
  independent : ∀ n : ℤ, n ≠ 0 → ℓ ^ n ∉ Subgroup.zpowers b.meridian
  longitude_zero : ℓ ∈ commutator K
  ab : Group.Abelianization K ≃* RimSurgery.Cyclic
  positive : ab (Group.Abelianization.of b.meridian) = Multiplicative.ofAdd 1

namespace Data
variable (s : Data P R G K)
abbrev d := curve s.cut s.pres
abbrev t := crossing s.cut s.pres
abbrev A := Rim.oldEdge s.a (s.ρ s.d) (s.central s.d)
abbrev B := RimSurgery.knotEdge s.b.meridian
abbrev Ambient := Amalgam.GroupPushout s.A s.B
abbrev I := Amalgam.left s.A s.B
abbrev J := Amalgam.right s.A s.B
abbrev U := s.I (s.ρ s.t)
abbrev L := longitude s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε
abbrev ψ := pushOff s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε
abbrev E := (s.I.comp s.A).range
abbrev r := RimSurgery.collapse s.A s.b.meridian s.ab s.positive

theorem retract_push (p : P) : s.r (s.ψ p) = s.ρ p :=
  DFunLike.congr_fun (collapse_pushOff s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε s.ab s.positive s.longitude_zero) p

theorem retract_longitude : s.r s.L = 1 := by
  rw [L,longitude,map_zpow,RimSurgery.collapse_longitude _ _ _ _ _ s.longitude_zero,one_zpow]

theorem edge_injective : Function.Injective s.A := by
  rintro ⟨n,b⟩ ⟨m,c⟩ he
  have hm : n = m := by
    exact (Rim.character_oldEdge s.a _ _ (s.zero s.d) (n,b)).symm.trans
      ((congrArg s.a.character he).trans (Rim.character_oldEdge s.a _ _ (s.zero s.d) (m,c)))
  subst m
  change s.a.meridian ^ n.toAdd * s.ρ s.d ^ b.toAdd = s.a.meridian ^ n.toAdd * s.ρ s.d ^ c.toAdd at he
  have h := mul_left_cancel he
  rw [← map_zpow, ← map_zpow] at h
  exact Prod.ext rfl (s.infinite (s.faithful h))

theorem product_injective : Function.Injective s.J := by
  apply Monoid.PushoutI.of_injective (i := true)
  intro i
  cases i
  · exact s.edge_injective
  · exact (Rim.proj_split s.b).injective

noncomputable abbrev T := Segment.tree s.A s.B s.edge_injective (Rim.proj_split s.b).injective
noncomputable abbrev e : s.T.E := Segment.baseDart s.A s.B s.edge_injective (Rim.proj_split s.b).injective
noncomputable abbrev v : s.T.V := s.T.src s.e
noncomputable abbrev w : s.T.V := s.T.tgt s.e

theorem edge_stabilizer : stabilizer s.Ambient s.e = s.E := Segment.baseDart_stabilizer ..
theorem source_stabilizer : stabilizer s.Ambient s.v = s.I.range := Segment.source_stabilizer ..
theorem target_stabilizer : stabilizer s.Ambient s.w = s.J.range := Segment.target_stabilizer ..

theorem edge_via_product : s.I.comp s.A = s.J.comp s.B :=
  MonoidHom.ext (fun z => Amalgam.edge_identification s.A s.B z)

theorem old_reflect (p : P) (he : s.ρ p ∈ s.A.range) : p ∈ Subgroup.zpowers s.d := by
  obtain ⟨⟨n,b⟩,h⟩ := he
  have hn := congrArg s.a.character h
  rw [Rim.character_oldEdge s.a _ _ (s.zero s.d),s.zero] at hn
  change n = 1 at hn
  subst n
  change s.a.meridian ^ (0 : ℤ) * s.ρ s.d ^ b.toAdd = s.ρ p at h
  rw [zpow_zero,one_mul,← map_zpow] at h
  exact ⟨_,s.faithful h⟩

theorem reflect_edge (p : P) (h : s.ψ p ∈ s.E) : p ∈ Subgroup.zpowers s.d := by
  obtain ⟨z,hz⟩ := h
  apply s.old_reflect
  use z
  exact (RimSurgery.collapse_old s.A s.b.meridian s.ab s.positive _).symm.trans
    ((congrArg s.r hz).trans (s.retract_push p))

theorem base_curve_mem : s.ψ s.d ∈ s.E := by
  use (1,Multiplicative.ofAdd 1)
  change s.I (s.a.meridian ^ (0:ℤ) * s.ρ s.d ^ (1:ℤ)) = _
  rw [zpow_zero,zpow_one,one_mul]
  exact (pushOff_on_cut ..).symm

theorem longitude_commutes_edge (g : s.Ambient) (hg : g ∈ s.E) : Commute g s.L := by
  change g ∈ (s.I.comp s.A).range at hg
  rw [s.edge_via_product] at hg
  obtain ⟨⟨n,b⟩,rfl⟩ := hg
  exact ((Commute.prod (s.peripheral.zpow_left n.toAdd) (Commute.one_right b)).map s.J).zpow_right _

theorem longitude_pow_out (n : ℤ) (hn : n ≠ 0) : s.L ^ n ∉ s.E := by
  change s.L ^ n ∉ (s.I.comp s.A).range
  rw [s.edge_via_product]
  rintro ⟨⟨k,b⟩,hq⟩
  change s.J (s.b.meridian ^ k.toAdd,b) = (s.J (s.ℓ,1) ^ (s.ε : ℤ)) ^ n at hq
  rw [← zpow_mul,← map_zpow] at hq
  exact s.independent _ (mul_ne_zero (Units.ne_zero s.ε) hn) ⟨k.toAdd,congrArg Prod.fst (s.product_injective hq)⟩

theorem push_crossing : s.ψ s.t = s.U * s.L := pushOff_on_crossing ..

/-- Orient the chosen coset edge from R to the inverse stable-letter
translate of R. Its point stabilizer is the positive boundary. -/
def incidence : HNNIncidence P where
  vertex := (cutInclusion s.cut s.pres).range
  edge := Subgroup.zpowers s.d
  stable := s.t⁻¹
  left := Subgroup.zpowers_le.mpr ⟨s.cut.plus,rfl⟩
  right := by
    rintro _ ⟨n,rfl⟩
    use s.cut.minus ^ n
    change _ = (s.t⁻¹)⁻¹ * (s.d ^ n) * s.t⁻¹
    rw [inv_inv]
    change _ = (MulAut.conj s.t) (s.d ^ n)
    simp only [map_zpow]
    exact congrArg (· ^ n) (boundary_relation s.cut s.pres).symm

private theorem fixes_old (g : G) : s.I g • s.v = s.v :=
  mem_stabilizer_iff.mp (s.source_stabilizer.symm ▸ (show s.I g ∈ s.I.range from ⟨g,rfl⟩))

private theorem fixes_product (k : K × RimSurgery.Cyclic) : s.J k • s.w = s.w :=
  mem_stabilizer_iff.mp (s.target_stabilizer.symm ▸ (show s.J k ∈ s.J.range from ⟨k,rfl⟩))

theorem longitude_fixes_mid : s.L • s.w = s.w := by
  apply mem_stabilizer_iff.mp
  exact (stabilizer s.Ambient s.w).zpow_mem (mem_stabilizer_iff.mpr (s.fixes_product (s.ℓ,1))) _

private theorem fixes_edge (g : P) (hg : g ∈ Subgroup.zpowers s.d) :
    s.ψ g • s.e = s.e := by
  apply mem_stabilizer_iff.mp
  rw [s.edge_stabilizer]
  obtain ⟨n,rfl⟩ := hg
  rw [map_zpow]
  exact s.E.zpow_mem s.base_curve_mem _

/-- Both half-edges lie in the genuine rim pushout tree. They meet at the
base product vertex and have the required cut-coset endpoints. -/
noncomputable def span : s.incidence.Span s.T s.ψ where
  v := s.v
  w := s.w
  dart j := if j then s.L⁻¹ • s.e else s.e
  src j := by
    cases j
    · simp [HNNIncidence.offset]
    · change s.T.src (s.L⁻¹ • s.e) = s.ψ s.t⁻¹ • s.v
      rw [s.T.src_smul,map_inv,s.push_crossing,mul_inv_rev,mul_smul]
      exact congrArg (s.L⁻¹ • ·) ((inv_smul_eq_iff.mpr (s.fixes_old _).symm).symm)
  tgt j := by
    cases j
    · rfl
    · change s.T.tgt (s.L⁻¹ • s.e) = s.w
      rw [s.T.tgt_smul,inv_smul_eq_iff,s.longitude_fixes_mid]
  fixVertex := by
    rintro _ ⟨v,rfl⟩
    change s.ψ (cutInclusion s.cut s.pres v) • s.v = _
    unfold ψ
    rw [pushOff_on_cut]
    exact s.fixes_old _
  fixDart := by
    intro g hg j
    have h := s.fixes_edge g hg
    cases j
    · exact h
    · change s.ψ g • s.L⁻¹ • s.e = s.L⁻¹ • s.e
      have hc := (s.longitude_commutes_edge _ (s.edge_stabilizer ▸ mem_stabilizer_iff.mpr h)).inv_right
      rw [← mul_smul,hc.eq,mul_smul,h]

private def factor (j : Bool) : s.Ambient := if j then s.L⁻¹ else 1

private theorem span_dart (j : Bool) : s.span.dart j = s.factor j • s.e := by
  cases j <;> simp [span,factor]

private theorem collapse_factor (j : Bool) : s.r (s.factor j) = 1 := by
  cases j <;> simp [factor,s.retract_longitude]

/-- The collapse detects the source edge subgroup even if the two flags
are different. This replaces the mixed-family normal-form argument. -/
theorem reflect_flags (p : P) (i j : Bool) (he : s.ψ p • s.span.dart j = s.span.dart i) :
    p ∈ s.incidence.edge := by
  rw [s.span_dart,s.span_dart] at he
  have hfix : (s.factor i)⁻¹ * s.ψ p * s.factor j ∈ stabilizer s.Ambient s.e := by
    rw [mem_stabilizer_iff,mul_smul,mul_smul,he,inv_smul_smul]
  rw [s.edge_stabilizer] at hfix
  obtain ⟨z,hz⟩ := hfix
  apply s.old_reflect
  refine ⟨z,?_⟩
  have h := congrArg s.r hz
  change s.r (s.I (s.A z)) = _ at h
  simpa only [RimSurgery.collapse_old,map_mul,map_inv,s.collapse_factor,inv_one,one_mul,mul_one,s.retract_push] using h

theorem flags_distinct : s.span.dart false ≠ s.span.dart true := by
  intro h
  change s.e = s.L⁻¹ • s.e at h
  apply s.longitude_pow_out (-1) (by decide)
  rw [zpow_neg_one,← s.edge_stabilizer,mem_stabilizer_iff]
  exact h.symm

theorem nonfold : ∀ e e' : s.incidence.subdivision.E,
    s.incidence.subdivision.src e = s.incidence.subdivision.src e' →
    s.span.toAmbient.mapE e = s.span.toAmbient.mapE e' → e = e' := by
  apply s.span.nonfolding s.flags_distinct (fun i p _ => s.reflect_flags p i i)
  intro p _ he
  exact s.flags_distinct (he.symm.trans (s.span.fixDart p (s.reflect_flags p false true he) true))

theorem edge_eq_join : s.E = Subgroup.zpowers (s.I s.a.meridian) ⊔ Subgroup.zpowers (s.ψ s.d) := by
  have hd : s.ψ s.d = s.I (s.ρ s.d) := pushOff_on_cut ..
  rw [hd]
  apply le_antisymm
  · rintro _ ⟨⟨n,b⟩,rfl⟩
    change s.I (s.a.meridian ^ n.toAdd * s.ρ s.d ^ b.toAdd) ∈ _
    rw [map_mul,map_zpow,map_zpow]
    exact Subgroup.mul_mem _ ((le_sup_left : Subgroup.zpowers _ ≤ _ ⊔ Subgroup.zpowers _) (Subgroup.zpow_mem_zpowers _ _))
      ((le_sup_right : Subgroup.zpowers _ ≤ Subgroup.zpowers _ ⊔ _) (Subgroup.zpow_mem_zpowers _ _))
  · apply sup_le
    · apply Subgroup.zpowers_le.mpr
      refine ⟨(Multiplicative.ofAdd 1,1),?_⟩
      change s.I (s.a.meridian ^ (1:ℤ) * s.ρ s.d ^ (0:ℤ)) = _
      simp
    · exact Subgroup.zpowers_le.mpr (hd ▸ s.base_curve_mem)

theorem midpoint_stabilizer :
    stabilizer s.Ambient ({s.T.rev (s.span.dart false),s.T.rev (s.span.dart true)} : Set s.T.E) = s.E := by
  have hs : stabilizer s.Ambient (s.T.rev s.e) = s.E := by
    rw [← s.edge_stabilizer]
    ext g
    simp only [mem_stabilizer_iff,← s.T.rev_smul]
    exact ⟨fun h => by simpa only [SerreGraph.rev_rev] using congrArg s.T.rev h, fun h => congrArg s.T.rev h⟩
  change stabilizer s.Ambient ({s.T.rev s.e,s.T.rev (s.L⁻¹ • s.e)} : Set s.T.E) = s.E
  rw [s.T.rev_smul]
  apply Eq.trans (PeripheralEdges.stabilizer_pair _ _ ?_ ?_) hs
  · intro g hg
    exact (s.longitude_commutes_edge g (hs ▸ hg)).inv_right
  · rw [hs]
    have he : (s.L⁻¹)^ (2:ℕ) = s.L ^ (-2:ℤ) := by rw [show (-2:ℤ) = -(2:ℕ) from rfl,zpow_neg,zpow_natCast,inv_pow]
    exact he.symm ▸ s.longitude_pow_out (-2) (by decide)

/-- Membership of the based surface image in the edge stabilizer is
exactly membership in the positive boundary subgroup. -/
theorem preimage_edge : s.E.comap s.ψ = Subgroup.zpowers s.d := by
  apply le_antisymm (fun p h => s.reflect_edge p h)
  exact Subgroup.zpowers_le.mpr s.base_curve_mem

private abbrev oldV (p : P) : s.incidence.subdivision.V := Sum.inl (QuotientGroup.mk p)
private abbrev midV (p : P) : s.incidence.subdivision.V := Sum.inr (QuotientGroup.mk p)

private theorem flag_path (p : P) (j : Bool) :
    Nonempty (s.incidence.subdivision.Path (s.oldV (p * s.incidence.offset j)) (s.midV p)) := by
  let e : s.incidence.subdivision.E := (QuotientGroup.mk p,j,false)
  exact ⟨(s.incidence.subdivision.dart e).toPath⟩

private theorem path_across (p : P) :
    Nonempty (s.incidence.subdivision.Path (s.oldV p) (s.oldV (p * s.t⁻¹))) := by
  obtain ⟨a⟩ := s.flag_path p false
  obtain ⟨b⟩ := s.flag_path p true
  have ha : s.incidence.offset false = 1 := rfl
  rw [ha,mul_one] at a
  exact ⟨a.comp b.reverse⟩

/-- The source coset subdivision is connected because the cut group and
stable letter generate the HNN extension. -/
theorem connected : s.incidence.subdivision.Connected := by
  have gen (x : s.cut.extension) (p : P) : Nonempty (s.incidence.subdivision.Path
      (s.oldV p) (s.oldV (p * s.pres.symm x))) := by
    induction x using HNNExtension.induction_on generalizing p with
    | of g =>
      have h : s.oldV p = s.oldV (p * s.pres.symm (HNNExtension.of g)) := by
        apply congrArg Sum.inl
        apply QuotientGroup.eq.mpr
        change p⁻¹ * (p * s.pres.symm (HNNExtension.of g)) ∈ (cutInclusion s.cut s.pres).range
        rw [inv_mul_cancel_left]
        exact ⟨g,rfl⟩
      exact ⟨Quiver.Path.nil.cast rfl h⟩
    | t =>
      obtain ⟨q⟩ := s.path_across (p * s.t)
      rw [mul_inv_cancel_right] at q
      exact ⟨q.reverse⟩
    | mul x y hx hy =>
      rw [map_mul,← mul_assoc]
      exact ⟨(hx p).some.comp (hy _).some⟩
    | inv x hx =>
      rw [map_inv]
      have q := (hx (p * (s.pres.symm x)⁻¹)).some
      rw [inv_mul_cancel_right] at q
      exact ⟨q.reverse⟩
  have old (p : P) : Nonempty (s.incidence.subdivision.Path (s.oldV 1) (s.oldV p)) := by
    simpa only [s.pres.symm_apply_apply,one_mul] using gen (s.pres p) 1
  refine ⟨⟨s.oldV 1⟩,s.incidence.subdivision.preconnected_of_forall_nonempty_path (s.oldV 1) ?_⟩
  rintro (q | q)
  · obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
    exact old p
  · obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨(old _).some.comp (s.flag_path p false).some⟩

/-- A reduced loop in the subdivision maps to a reduced loop of the same
length in the genuine pushout tree. Thus the cut coset subdivision itself
is a tree, without a separate HNN-to-graph-of-groups comparison. -/
theorem subdivision_tree : s.incidence.subdivision.IsTree := by
  refine ⟨s.connected,?_⟩
  intro u p hp
  let f := s.span.toAmbient
  have hq := s.T.isAcyclic _ _ (f.isReduced_mapPath s.nonfold p hp)
  apply Quiver.Path.eq_nil_of_length_zero
  exact (Prefunctor.length_mapPath f.toPrefunctor p).symm.trans (congrArg Quiver.Path.length hq)

/-- Proposition 8.2 at the level of the HNN-presented push-off. Vertices
and darts embed, and their vertex image is convex in the rim-surgery tree. -/
theorem embedded_subtree : (Function.Injective s.span.toAmbient.mapV ∧
    Function.Injective s.span.toAmbient.mapE) ∧
    s.T.IsConvex (Set.range s.span.toAmbient.mapV) :=
  ⟨immersion_injective s.subdivision_tree s.T.isTree _ s.nonfold,
    immersion_convex s.subdivision_tree s.T.isTree _ s.nonfold⟩

/-- Ambient conjugacy of any hyperbolic surface element reflects to
surface conjugacy in this actual surgery pushout. -/
theorem reflects (p : P) (hyp : s.T.IsHyperbolic (s.ψ p)) :
    CurveRecovery.reflectsCyclicConjugates s.ψ p := by
  apply s.span.reflects_hyperbolic s.subdivision_tree s.nonfold (fun g => Segment.endpoint_orbits_disjoint _ _ _ _ g)
    (s.I s.a.meridian) _ p hyp s.d
  · exact s.midpoint_stabilizer.le.trans s.edge_eq_join.le
  · intro q
    have he : s.J (s.b.meridian,1) = s.I s.a.meridian :=
      ConcreteRimStep.meridian_identification s.a s.b s.ρ s.d (s.central s.d)
    rw [← he]
    exact (pushOff_commutes_meridian s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε s.central s.peripheral q).symm

end Data
end EmbeddedSurfaces.SurgerySpan
