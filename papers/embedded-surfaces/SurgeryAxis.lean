import SurgerySpan

/-! The successive crossing in the rim pushout has translation length two.
Its two incident axis darts at the old vertex have meridional intersection. -/
namespace EmbeddedSurfaces.SurgerySpan
open Alexander HNNLongitude TauCeti TauCeti.GraphOfGroups SerreGraph MulAction
open scoped Pointwise
universe u v w
variable {P : Type v} [Group P] {G K : Type u} [Group G] [Group K] {R : Type w} [Group R]
namespace Data
variable (s : Data P R G K)

/-- The signed crossing number of a loop with the cut. -/
def exponent : P →* Multiplicative ℤ :=
  (HNNExtension.lift (1 : R →* Multiplicative ℤ) (Multiplicative.ofAdd 1)
    (φ := s.cut.glue) (by simp)).comp s.pres.toMonoidHom

theorem exponent_curve : s.exponent s.d = 1 := by
  simp [exponent,d,curve,cutInclusion]

theorem exponent_crossing : s.exponent s.t = Multiplicative.ofAdd 1 := by
  simp [exponent,t,crossing]

theorem old_crossing_out : s.ρ s.t ∉ s.A.range := by
  intro he
  obtain ⟨n,h⟩ := s.old_reflect s.t he
  have hχ := congrArg s.exponent h
  change s.exponent (s.d ^ n) = s.exponent s.t at hχ
  rw [map_zpow,s.exponent_curve,one_zpow,s.exponent_crossing] at hχ
  exact (zero_ne_one : (0 : ℤ) ≠ 1) hχ

theorem old_moves : s.U • s.e ≠ s.e := by
  intro he
  have hm : s.U ∈ s.E := s.edge_stabilizer ▸ mem_stabilizer_iff.mpr he
  obtain ⟨b,hb⟩ := hm
  apply s.old_crossing_out
  refine ⟨b,?_⟩
  exact (RimSurgery.collapse_old s.A s.b.meridian s.ab s.positive (s.A b)).symm.trans
    ((congrArg s.r hb).trans (RimSurgery.collapse_old ..))

theorem longitude_moves : s.L • s.e ≠ s.e := by
  intro he
  exact s.longitude_pow_out 1 one_ne_zero (by rw [zpow_one,← s.edge_stabilizer,mem_stabilizer_iff]; exact he)

theorem old_fixes : s.U • s.v = s.v := mem_stabilizer_iff.mp
  (s.source_stabilizer.symm ▸ (show s.U ∈ s.I.range from ⟨_,rfl⟩))

/-- A pushout element always preserves vertex type, so it never moves a
vertex a distance one. -/
theorem length_ne_one (g : s.Ambient) : s.T.translationLength g ≠ 1 := by
  let D := segment s.A s.B s.edge_injective (Rim.proj_split s.b).injective
  let : Group (π₁ D false) := @π₁.instGroup _ D false
  let π := bassSerreProjection D false
  obtain ⟨v,hv⟩ := s.T.exists_dist_eq_translationLength g
  intro h
  obtain ⟨e,hs,ht⟩ := exists_src_eq_and_tgt_eq_of_dist_eq_one (hv.trans h)
  have invariant : π.mapV (g • v : s.T.V) = π.mapV v :=
    bassSerreProjection_mapV_smul ((Segment.pathEquiv s.A s.B s.edge_injective (Rim.proj_split s.b).injective).symm g) v
  have eqn : SerreGraph.segment.tgt (π.mapE e) = SerreGraph.segment.src (π.mapE e) := by
    exact (SerreGraph.Hom.map_tgt _ π e).trans (((congrArg π.mapV ht).trans invariant).trans ((congrArg π.mapV hs).symm.trans (π.map_src e).symm))
  exact Bool.not_ne_self _ eqn

theorem crossing_hyperbolic : s.T.IsHyperbolic (s.ψ s.t) := by
  rw [s.push_crossing]
  let p := (s.T.dart s.e).toPath
  apply GTree.isHyperbolic_mul_of_isReduced (p := p)
  · exact Path.isReduced_toPath ..
  · exact fun h => Segment.endpoint_orbits_disjoint s.A s.B s.edge_injective (Rim.proj_split s.b).injective 1
      (by simpa only [one_smul] using h)
  · exact s.old_fixes
  · simp only [p,Path.darts_toPath,SerreGraph.dart_val,List.head?_cons,Option.mem_some_iff]
    rintro _ rfl; exact s.old_moves
  · exact s.longitude_fixes_mid
  · simp only [p,Path.darts_toPath,SerreGraph.dart_val,List.getLast?_singleton,Option.mem_some_iff]
    rintro _ rfl; exact s.longitude_moves

/-- The fundamental two-edge path passes through the old and product
vertices, both of which realize minimal displacement. -/
theorem crossing_axis : s.T.translationLength (s.ψ s.t) = 2 ∧
    s.v ∈ s.T.axis (s.ψ s.t) ∧ s.w ∈ s.T.axis (s.ψ s.t) := by
  let x := s.ψ s.t
  have hxw : x • s.w = s.U • s.w := by change (s.ψ s.t) • s.w = _; rw [s.push_crossing,mul_smul,s.longitude_fixes_mid]
  have h1 : s.T.dist s.v s.w ≤ 1 := dist_src_tgt_le_one s.e
  have h2 : s.T.dist s.w s.v ≤ 1 := (dist_comm s.w s.v) ▸ h1
  have hvu : s.T.dist s.v (s.U • s.w) ≤ 1 := by
    exact (s.old_fixes ▸ s.T.dist_smul s.U s.v s.w).le.trans h1
  have hwu : s.T.dist (s.U • s.w) (x • s.v) ≤ 1 := by
    rw [← hxw,s.T.dist_smul]
    exact h2
  have dv : s.T.dist s.v (x • s.v) ≤ 2 :=
    (dist_triangle (s.T.nonempty_path s.v (s.U • s.w)) (s.T.nonempty_path _ (x • s.v))).trans (Nat.add_le_add hvu hwu)
  have dw : s.T.dist s.w (x • s.w) ≤ 2 := by
    rw [hxw]
    exact (dist_triangle (s.T.nonempty_path s.w s.v) (s.T.nonempty_path _ (s.U • s.w))).trans (Nat.add_le_add h2 hvu)
  have hp : 0 < s.T.translationLength x := GTree.translationLength_pos_iff.mpr s.crossing_hyperbolic
  have hn := s.length_ne_one x
  have lv := s.T.translationLength_le x s.v
  have lw := s.T.translationLength_le x s.w
  change s.T.translationLength x = 2 ∧ _
  exact ⟨by omega,show s.T.dist s.v (x • s.v) = s.T.translationLength x by omega,
    show s.T.dist s.w (x • s.w) = s.T.translationLength x by omega⟩

theorem crossing_rootFree : FreeBoundary.RootFree (s.ψ s.t) := by
  intro g n he
  have h := s.crossing_axis.1
  rw [← he,GTree.translationLength_zpow] at h
  have hn := s.length_ne_one g
  have hpos : 0 < s.T.translationLength g := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h; contradiction
  have hmin : 2 ≤ s.T.translationLength g := by omega
  have h₁ : n.natAbs ≠ 0 := by intro hz; rw [hz,zero_mul] at h; contradiction
  have h₂ : n.natAbs < 2 := by
    by_contra! hge
    have := Nat.mul_le_mul hge hmin
    omega
  omega

theorem cut_injective : Function.Injective (cutInclusion s.cut s.pres) :=
  s.pres.symm.injective.comp (HNNExtension.of_injective (φ := s.cut.glue))

private theorem old_injective : Function.Injective s.I := by
  intro x y h
  exact (RimSurgery.collapse_old s.A s.b.meridian s.ab s.positive x).symm.trans
    ((congrArg s.r h).trans (RimSurgery.collapse_old ..))

/-- The absence of common nontrivial powers of the two oriented cut
boundaries kills the boundary component of an old-vertex intersection. -/
theorem boundary_cancel (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥)
    (b c : ℤ) (he : MulAut.conj (s.ρ s.t) (s.ρ s.d ^ c) = s.ρ s.d ^ b) :
    s.ρ s.d ^ b = 1 := by
  let f := s.ρ.comp (cutInclusion s.cut s.pres)
  have hc : MulAut.conj (s.ρ s.t) (s.ρ s.d) = f s.cut.minus := by
    change MulAut.conj (s.ρ (crossing s.cut s.pres)) (s.ρ (curve s.cut s.pres)) = s.ρ (cutInclusion s.cut s.pres s.cut.minus)
    simpa only [MulAut.conj_apply,map_mul,map_inv] using congrArg s.ρ (boundary_relation s.cut s.pres)
  rw [map_zpow,hc] at he
  change f s.cut.minus ^ c = f s.cut.plus ^ b at he
  rw [← map_zpow,← map_zpow] at he
  have hinj : Function.Injective f := s.faithful.comp s.cut_injective
  have hb : s.cut.plus ^ b ∈ Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus :=
    ⟨Subgroup.zpow_mem_zpowers _ _,⟨c,hinj he⟩⟩
  rw [disjoint] at hb
  change s.cut.plus ^ b = 1 at hb
  change f s.cut.plus ^ b = 1
  rw [← map_zpow,hb,map_one]

theorem old_axis_darts (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥) :
    stabilizer s.Ambient s.e ⊓ stabilizer s.Ambient (s.U • s.e) ≤ Subgroup.zpowers (s.I s.a.meridian) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,s.edge_stabilizer]
  rintro _ ⟨⟨⟨n,b⟩,rfl⟩,_,⟨⟨m,c⟩,rfl⟩,he⟩
  have hf (z : G) : (MulAut.conj s.U) (s.I z) = s.I ((MulAut.conj (s.ρ s.t)) z) := by
    simp [U,MulAut.conj_apply]
  change (MulAut.conj s.U) (s.I (s.A (m,c))) = s.I (s.A (n,b)) at he
  rw [hf] at he
  have h := s.old_injective he
  have hn := congrArg s.a.character h
  change s.a.character (s.ρ s.t * s.A (m,c) * (s.ρ s.t)⁻¹) = s.a.character (s.A (n,b)) at hn
  simp only [map_mul,map_inv,s.zero,inv_one,mul_one,one_mul] at hn
  have hmn : m = n := (Rim.character_oldEdge s.a _ _ (s.zero s.d) (m,c)).symm.trans
    (hn.trans (Rim.character_oldEdge s.a _ _ (s.zero s.d) (n,b)))
  subst m
  have hμ : (MulAut.conj (s.ρ s.t)) s.a.meridian = s.a.meridian := by
    rw [MulAut.conj_apply,(s.central s.t).symm.eq,mul_inv_cancel_right]
  change (MulAut.conj (s.ρ s.t)) (s.a.meridian^n.toAdd * s.ρ s.d^c.toAdd) =
    s.a.meridian^n.toAdd * s.ρ s.d^b.toAdd at h
  rw [map_mul,map_zpow,hμ] at h
  have hb := s.boundary_cancel disjoint b.toAdd c.toAdd (mul_left_cancel h)
  refine ⟨n.toAdd,?_⟩
  change (s.I s.a.meridian)^n.toAdd = s.I (s.a.meridian^n.toAdd * s.ρ s.d^b.toAdd)
  rw [hb,mul_one,map_zpow]

theorem axis_kernel (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥) :
    fixingSubgroup s.Ambient (s.T.axis (s.ψ s.t)) = Subgroup.zpowers (s.I s.a.meridian) := by
  have hcross : Commute (s.I s.a.meridian) (s.ψ s.t) := by
    have hm : s.J (s.b.meridian,1) = s.I s.a.meridian :=
      ConcreteRimStep.meridian_identification s.a s.b s.ρ s.d (s.central s.d)
    rw [← hm]
    exact pushOff_commutes_meridian s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε s.central s.peripheral s.t
  apply AxisRigidity.kernel_of_two_darts s.T s.crossing_hyperbolic hcross _ s.e (s.U • s.e) _ (s.old_axis_darts disjoint)
  · refine ⟨s.v,mem_stabilizer_iff.mp ?_⟩
    rw [s.source_stabilizer]
    exact ⟨_,rfl⟩
  · intro e he
    rcases Set.mem_insert_iff.mp he with he | he
    · subst e; exact s.crossing_axis.2
    · have he' : e = s.U • s.e := he
      rw [he',s.T.src_smul,s.T.tgt_smul,s.old_fixes]
      refine ⟨s.crossing_axis.2.1,?_⟩
      have hw : s.ψ s.t • s.w ∈ s.T.axis (s.ψ s.t) :=
        (s.T.smul_mem_axis_iff_of_commute (Commute.refl _)).mpr s.crossing_axis.2.2
      rwa [s.push_crossing,mul_smul,s.longitude_fixes_mid,← s.push_crossing] at hw

end Data
end EmbeddedSurfaces.SurgerySpan
