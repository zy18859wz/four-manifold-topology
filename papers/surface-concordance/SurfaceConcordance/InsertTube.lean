import SurfaceConcordance.InsertTubeProfiles
import SurfaceConcordance.InsertTubeDescend

/-! The annular connected sum of actual maps is in the relative class
of the pinch. Neither the homotopy nor its effect on the based class is
assumed. All patch equations are on the two excised disks, the punctured
pieces and the parametrized tube itself. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric Concat
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c)
namespace Tube

def axis {x y : X} (D : C(I × Euc 3,X)) (start : D (0,0) = x) (finish : D (1,0) = y) :
    Path x y where
  toFun r := D (r,0)
  continuous_toFun := D.continuous.comp (continuous_id.prodMk continuous_const)
  source' := start
  target' := finish

theorem change_pole {x : X} (a b : C(T,X)) (ha : a c.pole = x)
    (η : Path x (b c.pole)) (G : C(I × T,X)) (first : ∀ z, G (0,z) = a z)
    (last : ∀ z, G (1,z) = b z) (track : ∀ r, G (r,c.pole) = η r) :
    moveClass η (atPole c a ha) = atPole c b rfl := by
  apply ((External.transport_three η).choose_spec (atPole c a ha) (cubeLoop c b)).mpr
  let g : GenLoop (Fin 3) X x :=
    ⟨a.comp c.param,fun z hz => (congrArg a ((c.boundary z).mpr hz)).trans ha⟩
  refine ⟨g,rfl,⟨⟨⟨fun z => G (z.1,c.param z.2),G.continuous.comp
    (continuous_fst.prodMk (c.param.continuous.comp continuous_snd))⟩,
    fun z => first _,fun z => last _⟩,fun t z hz => ?_⟩⟩
  change G (t,c.param z) = η t
  rw [(c.boundary z).mpr hz,track]

variable [CompactSpace S] [T2Space S] [T2Space T]
    (J : Annulus P) (A : C(S × I,X)) (b : C(T,X)) (B : C(S × I,X)) (D : C(I × Euc 3,X))
    (start : D (0,0) = A P.x) (finish : D (1,0) = b c.pole)
    (cyl : ∀ z, B (J.ann z) = D (z.1,z.2.val))
    (outside : ∀ z, z ∉ range J.ann → z ∉ P.j.source → B z = A (P.d z))
    (inside : ∀ z, z ∉ range J.ann → z ∈ P.j.source → B z = b (P.j z))
    (capA : ∀ t u, A (P.d (J.ann (low t,u))) = D (0,(1-(t:ℝ)) • u.val))
    (capB : ∀ t u, b (P.sph (J.ann (high t,u))) = D (1,(t:ℝ) • u.val))
include cyl outside inside capA capB in
theorem contraction_family :
    ∃ a : C(T,X), ∃ ha : a c.pole = A P.x,
      moveClass (axis D start finish) (atPole c a ha) = atPole c b rfl ∧
      ∃ L : C(I × (S × I),X), (∀ z, L (0,z) = B z) ∧
        (∀ z, L (1,z) = P.glue A a ha z) ∧
        (∀ r z, L (r,J.ann z) = shrink D (r,z)) ∧
        ∀ r z, z ∉ range J.ann → L (r,z) = B z := by
  obtain ⟨L,onL,offL⟩ := J.extend B (shrink D) (fun r z h => (profiles D r z h).1.trans (cyl z).symm)
  obtain ⟨R,onR,offR⟩ := J.extend B (slide D) (fun r z h => (profiles D r z h).2.trans (cyl z).symm)
  let η := axis D start finish
  have face (r z) (hz : z ∈ frontier P.j.source) : R (r,z) = η r := by
    obtain ⟨u,rfl⟩ := J.seam _ hz
    exact (onR r _).trans (slide_seam D r u)
  obtain ⟨G,pole,proj⟩ := P.descend R η.toContinuousMap face
  let a : C(T,X) := G.comp ((ContinuousMap.const T 0).prodMk (.id _))
  have ha : a c.pole = A P.x := (pole 0).trans start
  have last (w) : G (1,w) = b w := by
    by_cases h : w = c.pole
    · subst w; exact (pole 1).trans finish
    have hw : w ∈ P.j.target := by rw [P.target]; exact h
    let z := P.j.symm w
    have hz : z ∈ P.j.source := P.j.map_target hw
    rw [← show P.j z = w from P.j.right_inv hw,proj _ _ hz]
    by_cases zstrip : z ∈ range J.ann
    · obtain ⟨⟨t,u⟩,eq⟩ := zstrip
      rw [← eq] at hz ⊢
      rcases le_total t mid with lo|hi
      · exact (J.out (unlow t) u ((low_unlow lo).symm ▸ hz)).elim
      rw [← P.same _ hz,← high_unhigh hi,onR,slide_high,capB]
    rw [offR _ _ zstrip,inside _ zstrip hz]
  refine ⟨a,ha,change_pole a b ha η G (fun _ => rfl) last pole,?_⟩
  have first (z) : L (0,z) = B z := by
    by_cases h : z ∈ range J.ann
    · obtain ⟨w,rfl⟩ := h
      rw [onL,shrink_start,cyl]
    exact offL 0 _ h
  have endmap (z) : L (1,z) = P.glue A a ha z := by
    have e : L (1,z) = R (0,z) := by
      by_cases h : z ∈ range J.ann
      · obtain ⟨w,rfl⟩ := h
        rw [onL,onR,meet]
      rw [offL _ _ h,offR _ _ h]
    rw [e]
    by_cases hz : z ∈ P.j.source
    · rw [P.from_source _ _ _ hz]
      exact (proj 0 z hz).symm
    rw [P.from_outer _ _ _ hz]
    by_cases h : z ∈ range J.ann
    · obtain ⟨⟨t,u⟩,rfl⟩ := h
      have le : t ≤ mid := by
        by_contra! lt
        apply hz
        have ne : unhigh t ≠ 0 := fun h => lt.ne
          ((join_eq.trans (congrArg high h.symm)).trans (high_unhigh lt.le))
        exact high_unhigh lt.le ▸ J.inside (unhigh t) u ne
      rw [← low_unlow le,onR,slide_low,capA]
    rw [offR _ _ h,outside _ h hz]
  exact ⟨L,first,endmap,onL,offL⟩

include cyl outside inside capA capB in
theorem contraction :
    ∃ a : C(T,X), ∃ ha : a c.pole = A P.x,
      moveClass (axis D start finish) (atPole c a ha) = atPole c b rfl ∧
      B.HomotopicRel (P.glue A a ha) {z | z.2 = 0 ∨ z.2 = 1} := by
  obtain ⟨a,ha,cls,L,first,endmap,_,offL⟩ :=
    contraction_family P J A b B D start finish cyl outside inside capA capB
  refine ⟨a,ha,cls,⟨⟨⟨L,first,endmap⟩,fun r z hz => offL _ z ?_⟩⟩⟩
  rintro ⟨v,rfl⟩
  exact Or.elim hz (J.ends v).1 (J.ends v).2


/-- A full space-time comparison. For a tube in the interior the contraction
runs through collared tracks, stationary at every point outside the annulus.
This applies to any attaching site and any ball containing the annulus. -/
theorem contraction_tracks {f g : C(S,X)} (U V : Track f g) (b' : C(T,X × I))
    (D' : C(I × Euc 3,X × I)) (start' : D' (0,0) = U.map P.x)
    (finish' : D' (1,0) = b' c.pole)
    (tube : ∀ z, 0 < (D' z).2 ∧ (D' z).2 < 1)
    (cyl' : ∀ z, V.map (J.ann z) = D' (z.1,z.2.val))
    (outside' : ∀ z, z ∉ range J.ann → z ∉ P.j.source → V.map z = U.map (P.d z))
    (inside' : ∀ z, z ∉ range J.ann → z ∈ P.j.source → V.map z = b' (P.j z))
    (capA' : ∀ t u, U.map (P.d (J.ann (low t,u))) = D' (0,(1-(t:ℝ)) • u.val))
    (capB' : ∀ t u, b' (P.sph (J.ann (high t,u))) = D' (1,(t:ℝ) • u.val)) :
    ∃ a : C(T,X × I), ∃ ha : a c.pole = U.map P.x,
      moveClass (axis D' start' finish') (atPole c a ha) = atPole c b' rfl ∧
      ∃ L : I → Track f g, (Continuous fun w : I × (S × I) => (L w.1).map w.2) ∧
        L 0 = V ∧ (L 1).map = P.glue U.map a ha ∧
        ∀ r z, z ∉ range J.ann → (L r).map z = V.map z := by
  obtain ⟨a,ha,cls,K,first,last,onK,offK⟩ :=
    contraction_family P J U.map b' V.map D' start' finish' cyl' outside' inside' capA' capB'
  let _ : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have near (t : I) (ht : t = 0 ∨ t = 1) :
      ∀ᶠ s in 𝓝 t, ∀ z : S, (z,s) ∉ range J.ann := by
    let A := Set.range fun z => (J.ann z).2
    have cl : IsClosed A := (isCompact_range J.ann.continuous.snd).isClosed
    have miss : t ∉ A := by
      rintro ⟨z,rfl⟩
      exact ht.elim (J.ends z).1 (J.ends z).2
    filter_upwards [cl.isOpen_compl.mem_nhds miss] with s hs z
    rintro ⟨y,h⟩
    exact hs ⟨y,congrArg Prod.snd h⟩
  let L (r : I) : Track f g :=
    { map := ⟨fun z => K (r,z),K.continuous.comp (continuous_const.prodMk continuous_id)⟩
      bottom := by
        filter_upwards [near 0 (.inl rfl),V.bottom] with t ht hv z
        exact (offK r _ (ht z)).trans (hv z)
      top := by
        filter_upwards [near 1 (.inr rfl),V.top] with t ht hv z
        exact (offK r _ (ht z)).trans (hv z)
      interior := by
        intro z t h k
        change 0 < (K (r,(z,t))).2 ∧ (K (r,(z,t))).2 < 1
        by_cases hz : (z,t) ∈ range J.ann
        · rw [← hz.choose_spec,onK]
          exact tube _
        rw [offK _ _ hz]
        exact V.interior z t h k }
  refine ⟨a,ha,cls,L,K.continuous,?_,ContinuousMap.ext last,offK⟩
  exact Track.mk.injEq _ _ _ _ _ _ _ _ |>.mpr (ContinuousMap.ext first)

end Tube
end SurfaceConcordance.Sphere
