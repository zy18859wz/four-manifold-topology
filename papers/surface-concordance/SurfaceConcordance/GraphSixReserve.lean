import SurfaceConcordance.GraphSixCores

/-! A common closed reserve with nonempty interior on the surface,
simultaneously disjoint from every attached band. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def envelope (a : C(Ann,Q)) := range includeV ∪ range (includeQ.comp a)

theorem envelope_closed (a : C(Ann,Q)) : IsClosed (envelope a) :=
  (isCompact_range includeV.continuous).isClosed.union
    (isCompact_range (includeQ.comp a).continuous).isClosed

theorem band_in_envelope {a : C(Ann,Q)} {n : ℤ} {b : C(Mobius,N)}
    (old : ∀ x, b (shrink x) = includedBand n x)
    (added : ∀ z, b (outer z) = includeQ (a z)) : range b ⊆ envelope a := by
  rintro _ ⟨x,rfl⟩
  rcases mobius_union x with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact .inl ⟨Klein.band n t,(old t).symm⟩
  · exact .inr ⟨t,(added t).symm⟩

theorem reserve_at {a : C(Ann,Q)} {x : N} (h : x ∉ envelope a) :
    ∃ Z : Set N, IsClosed Z ∧ x ∈ interior Z ∧ Disjoint (envelope a) Z := by
  obtain ⟨Z,hz,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    ((envelope_closed a).isOpen_compl.mem_nhds h)
  exact ⟨Z,cl,mem_interior_iff_mem_nhds.mpr hz,disjoint_left.mpr fun _ m k => sub k m⟩

theorem sheet_outside {d : ℕ} (hd : 0 < d) :
    ∃ x : ↥(sheets d), inclusion d x ∉ envelope (straight hd) := by
  obtain ⟨x,hx⟩ := site_onto hd (B (Concat.mid,0))
  refine ⟨x,?_⟩
  rintro (⟨v,e⟩|⟨z,e⟩)
  · exact over_V_free hd (v:=v) (congrArg fold e.symm) x.property
  · have eq : folded d x = straight hd z :=
      attach.inj_left ((folded_eq d x).trans (congrArg fold e.symm))
    exact away (Concat.mid,0) ⟨(Concat.mid,z.2),
      (congrArg (fun q : Q => q.1) eq).symm.trans hx⟩

theorem torus_outside : ∃ x : Tor, torusMap x ∉ envelope elbow := by
  let x : Tor := (0,ang ((↑(0:I):ℝ)/2))
  have h : torusMap x = includeQ (c₀ 0,0) := torus_left 0 0
  refine ⟨x,?_⟩
  rintro (⟨v,e⟩|⟨z,e⟩)
  · obtain ⟨a,ha,_⟩ := (attach.cross (c₀ 0,0) v).mp
      (duplicate.inj_left (e.trans h).symm)
    exact seam_out a ⟨0,(congrArg (fun q : Q => q.1) ha).symm⟩
  · have eq : elbow z = (c₀ 0,0) := embed_Q.injective (e.trans h)
    have k : unitInterval.symm (min z.1 Concat.mid) = 0 := congrArg (fun q : Q => q.2) eq
    have l : (1:I) ≤ Concat.mid := (unitInterval.symm_eq_zero.mp k) ▸ min_le_right z.1 Concat.mid
    change (1:ℝ) ≤ 1/2 at l
    norm_num at l

theorem sheet_reserve {d : ℕ} (hd : 0 < d) :
    ∃ (s : ↥(sheets d)) (Z : Set N), IsClosed Z ∧ inclusion d s ∈ interior Z ∧
      Disjoint (range includeV ∪ range (includeQ.comp (straight hd))) Z := by
  obtain ⟨x,h⟩ := sheet_outside hd
  exact ⟨x,reserve_at h⟩

theorem torus_reserve :
    ∃ (s : Tor) (Z : Set N), IsClosed Z ∧ torusMap s ∈ interior Z ∧
      Disjoint (range includeV ∪ range (includeQ.comp elbow)) Z := by
  obtain ⟨x,h⟩ := torus_outside
  exact ⟨x,reserve_at h⟩

/-- Topological realization, including the based subgroups with the
old-circle basepoint and the explicit access paths along the annuli. -/
theorem reserved_surfaces (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ HasBicollar f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (c : C(Cycle,S)) (a : C(Ann,Q)) (H : oldCircle.Homotopy (f.comp c)),
          IsClosedEmbedding c ∧ IsClosedEmbedding a ∧ (∀ z, H z = includeQ (a z)) ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∃ (s : S) (Z : Set N), IsClosed Z ∧ f s ∈ interior Z ∧
            Disjoint (range includeV ∪ range (includeQ.comp a)) Z) ∧
          (∀ n : ℤ, ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
            (∀ x, b (shrink x) = includedBand n x) ∧
            (∀ z, b (outer z) = includeQ (a z)) ∧
            (∀ u, b (rim u) = f (c u)) ∧ b ⁻¹' range f = range rim) ∧
          let K := surfaceImage f (c 0) (accessPath H)
          K ≤ detector.ker ∧
          (∀ n : ℤ, coreN n ^ 2 ∈ K ∧ reverseLabel K (label K (coreN n)) =
            label K (coreN n) ∧ label K (coreN n) ≠ label K 1) ∧
          Function.Injective (fun n : ℤ => label K (coreN n)) := by
  obtain _|d := g
  · omega
  by_cases hd : d = 0
  · subst d
    exact ⟨Tor,inferInstance,inferInstance,inferInstance,inferInstance,
      External.torus_surface.1,External.torus_surface.2,
      torusMap,torus_closed,torus_bicollar,torus_nonseparating,torus_pi_injective,
      ⟨torusLift,torus_lift_closed,torus_projection,torus_split⟩,
      torusCircle,elbow,torusTrace,circle_closed elbow_emb elbow_end,elbow_emb,fun _ => rfl,
      circle_essential torusTrace,torus_reserve,torus_bands,torusGroup_kernel,torus_labels⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  refine ⟨↥(sheets d),inferInstance,inferInstance,inferInstance,
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected pos),sheets_oriented pos,
    sheets_genus pos,inclusion d,inclusion_closed d,inclusion_bicollar pos,?_,
    inclusion_pi_injective pos,⟨liftSheets d,sheets_lift_closed d,sheets_projection d,?_⟩,
    sheetCircle d,straight pos,sheetTrace pos,circle_closed (straight_emb pos) (straight_end pos),
    straight_emb pos,fun _ => rfl,circle_essential (sheetTrace pos),sheet_reserve pos,?_,
    sheetGroup_kernel pos,sheet_labels pos⟩
  · rw [inclusion_range]
    exact sheets_nonseparating pos
  · rw [inclusion_range]
    exact sheets_split d
  · simp only [inclusion_range]
    exact sheet_bands pos

end SurfaceConcordance.GraphBuild.Cyclic
