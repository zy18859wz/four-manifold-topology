import SurfaceConcordance.EightSphere
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (Euc 4) Z] [IsManifold (𝓡 4) ∞ Z] [ConnectedSpace Z]
set_option Elab.async false

variable {D : Disks 4 Unit Z} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : Z → X} {j : PairSpace → X} {a c : Round}

variable {f : C(S,Z)} {B : Patch f}

/-- Tube the surface to the first sphere, missing the entire closed box
of the move and preserving the marked point outside that box. -/
theorem surgery
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (sm : B.Smooth)
    (p v : S) {A L : Set Z} (ca : IsCompact A) (ins : range B.P ⊆ A)
    (hp : f p ∉ A) (hv : f v ∈ A)
    (op : IsOpen L) (lc : IsConnected L) (mem : f p ∈ L) (la : Disjoint L A)
    (G : Step X D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (r : ExteriorMap T (G.limb ()) j)
    (left : range (D.e ()) ⊆ L) (off : range f ∪ A ⊆ (range (D.e ()))ᶜ)
    (avoid : ∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ c) :
    ∃ (F : C(S,X)) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
      (d : C(Round,X)) (s : S) (Q : Patch F) (sq : Q.Smooth) (O : Set S),
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d ∧ Framed d ∧ DualPoint F d s a ∧
      Disjoint (range d) (range Q.P) ∧ (∀ z,Q.P z = i (B.P z)) ∧
      AccessOff f F i v O ∧ v ∉ O ∧ Disjoint (range B.j) O ∧
      ∃ (φ : FundamentalGroup Z (f p) ≃* FundamentalGroup X (F p))
        (u : finish Q sq eF p = F p), CarriesLoops i (range f ∪ A) φ.toMonoidHom ∧
        FundamentalGroup.map F p = φ.toMonoidHom.comp (FundamentalGroup.map f p) ∧
        FundamentalGroup.mapOfEq (finish Q sq eF) u = FundamentalGroup.map F p := by
  obtain ⟨g,d,gm,dm,sub,eg,ed,frame,meet,uniq,tr⟩ := spheres G r avoid
  obtain ⟨s,_,O,R,_,sz,_,oo,_,so,pr,ol,_,sep⟩ :=
    choose_source p (f ⁻¹' L) (op.preimage f.continuous) mem
  have np : p ∉ O := disjoint_right.mp sep pr
  have away (x) (h : f x ∈ A) : x ∉ O := fun m => disjoint_left.mp la (ol m) h
  have nv := away v hv
  have oj : Disjoint (range B.j) O := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩
    exact away _ (ins ⟨_,(B.initial x).symm⟩)
  let H := (univ : Set Round) ×ˢ {c}
  have cb : IsCompact H := isCompact_univ.prod isCompact_singleton
  have rb : Disjoint ((univ : Set Round) ×ˢ {c}ᶜ) H :=
    disjoint_left.mpr fun _ h hy => h.2 hy.2
  have right : range (T.e ()) ⊆ ((univ : Set Round) ×ˢ {c}ᶜ) :=
    fun z hz => ⟨mem_univ _,(avoid z hz).2⟩
  have k : (a,-c) ∉ range (T.e ()) := fun h => (avoid _ h).1 rfl
  obtain ⟨U,ou,pc,start,last,ua,ub⟩ :=
    passage_open G eD eT l r lc (right_connected c) left right ca cb la rb
      (f s) sz (off (.inl (mem_range_self s)))
      (a,-c) ⟨mem_univ _,(ne_neg_of_mem_unit_sphere ℝ c).symm⟩ k
  have dy : range d ⊆ j '' H := by
    rintro _ ⟨t,rfl⟩
    exact ⟨(t,c),⟨mem_univ _,rfl⟩,(dm t).symm⟩
  have ex := disjoint_exteriors G l r
  let K := range f ∪ A
  have loc (x) (hx : x ∈ K) := (l _ (off hx)).2
  have inj := (l.inj G.left.injective).mono off
  let old := protectedMap i K loc f subset_union_left
  have eo : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ old :=
    protected_embedding i K inj loc ef subset_union_left
  have rr : range old ⊆ i '' (range (D.e ()))ᶜ := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,off (.inl (mem_range_self y)),rfl⟩
  have gg := subset_union_left.trans sub
  have dd := subset_union_right.trans sub
  have clear : Disjoint (U ∪ range old) (range d) :=
    disjoint_union_left.mpr ⟨ub.mono_right dy,ex.mono rr dd⟩
  have avoidA : Disjoint (U ∪ range g) (i '' A) :=
    disjoint_union_left.mpr ⟨ua,ex.symm.mono gg (image_mono (subset_union_right.trans off))⟩
  obtain ⟨F,eF,same,conf,paths,_,hit,only,reg,_⟩ :=
    replace_by_sphere old g d eo eg ed (ex.mono rr gg) s c a meet uniq tr O oo so U ou pc
      start (by rwa [gm]) clear
  have agree : EqOn F (i ∘ f) (f ⁻¹' A) := fun y hy => same y (away y hy)
  have no : F ⁻¹' (i '' A) ⊆ f ⁻¹' A := by
    intro y hy
    by_cases h : F y = old y
    · obtain ⟨z,hz,ze⟩ := hy
      have eq := inj (.inr hz) (.inl (mem_range_self y)) (ze.trans h)
      exact show f y ∈ A from eq ▸ hz
    exact (disjoint_left.mp avoidA (conf y h).2 hy).elim
  let Q := B.transfer i A (inj.mono subset_union_right) (fun x hx => loc x (.inr hx)) agree no ins
  have sq : Q.Smooth := B.transfer_smooth i A (inj.mono subset_union_right)
    (fun x hx => loc x (.inr hx)) agree no ins sm
  have miss : Disjoint (range d) (range Q.P) := by
    apply ex.symm.mono dd
    rintro _ ⟨z,rfl⟩
    exact ⟨_,off (.inr (ins (mem_range_self z))),rfl⟩
  have acc (x) (nx : x ∉ O) : AccessOff f F i x O := by
    intro z nz η
    obtain ⟨ξ,h,eq⟩ := paths x z nx nz η
    exact ⟨ξ,h,fun r => (eq r).symm⟩
  letI := chart_pathConnected (M:=Z) (𝓡 4)
  obtain ⟨φ,hφ⟩ := old_loop_iso G eD eT l K off (.inl (mem_range_self p))
    (show i (f p) = F p from (same p np).symm)
  have eq := CarriesLoops.after_disk (j:=i) (g:=F) (ContinuousMap.id X) hφ
    subset_union_left np (acc p np)
  rw [map_at_refl,map_at_refl] at eq
  have po : p ∉ range Q.j := by
    rintro ⟨z,hz⟩
    exact hp (hz ▸ ins ⟨_,(B.initial z).symm⟩)
  have fix (t) := Q.outside p t po
  have u : finish Q sq eF p = F p := fix 1
  let M : Track F (finish Q sq eF) := Q.track (Q.smooth sq eF.contMDiff).continuous
  have eq' := constant_hom M p (Path.refl _) (based u) (fun _ => rfl) (fun _ => rfl) fix
  rw [map_at_refl,eq_map] at eq'
  exact ⟨F,eF,d,s,Q,sq,O,ed,frame,⟨hit,only,reg⟩,miss,fun _ => rfl,acc v nv,nv,oj,
    φ,u,hφ,eq,eq'.symm⟩

end SurfaceConcordance.CompactExample
