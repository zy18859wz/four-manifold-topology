import SurfaceConcordance.EightQiaoSmooth
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (T : I → Track (flat f) (flat g))
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

def RegularFamily :=
  ContMDiff ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel ∞ (fun z : Box S => (T z.1).map z.2) ∧
  ∀ (z : I × (S × I) × (S × I)), z.2.1 ≠ z.2.2 → (T z.1).map z.2.1 = (T z.1).map z.2.2 →
    0 < z.1 → z.1 < 1 → NormalSurjective familyModel raisedTrackModel
      (fun u => (T u.1).map u.2.1) (fun u => (T u.1).map u.2.2) z

def FaceNormal (F : Track (flat f) (flat g)) := ∀ q : OrderedDouble F.map,
    NormalSurjective pairModel raisedTrackModel (F.map ∘ Prod.fst) (F.map ∘ Prod.snd) q.val

theorem flat_inj {u : C(S,X)} (h : Function.Injective u) : Function.Injective (flat u) :=
  fun _ _ e => h (congrArg Prod.fst e)

theorem target_interior {y : (X × Raised.Circle) × I} (h : 0 < y.2 ∧ y.2 < 1) :
    raisedTrackModel.IsInteriorPoint y := by
  change y ∈ raisedTrackModel.interior _
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint,Icc_isInteriorPoint_interior h⟩

theorem fixed_normal (d : CollarData T) (fi : Function.Injective f) (gi : Function.Injective g)
    (g₀ : FaceNormal (T 0)) (g₁ : FaceNormal (T 1)) (r : I) (u v : S × I)
    (hu : (r,u) ∈ zone d.R d.B) (hv : (r,v) ∈ zone d.R d.B)
    (n : u ≠ v) (e : (T r).map u = (T r).map v) :
    NormalSurjective pairModel raisedTrackModel ((T r).map ∘ Prod.fst) ((T r).map ∘ Prod.snd) (u,v) := by
  by_cases hr : r ∈ d.R
  · have hn : FaceNormal (T r) := hr.elim (fun h => d.er₀ _ h ▸ g₀) (fun h => d.er₁ _ h ▸ g₁)
    exact hn ⟨_,n,e⟩
  have a := hu.resolve_left hr
  have b := hv.resolve_left hr
  have clock (y : S × I) (h : y.2 ∈ d.B) : ((T r).map y).2 = y.2 := by
    rcases h with h|h
    · exact congrArg Prod.snd (d.et₀ _ h r y.1)
    · exact congrArg Prod.snd (d.et₁ _ h r y.1)
  have ht := (clock u a).symm.trans ((congrArg Prod.snd e).trans (clock v b))
  exfalso
  apply n
  apply Prod.ext _ ht
  rcases a with a|a
  · exact flat_inj fi (congrArg Prod.fst ((d.et₀ _ a r u.1).symm.trans (e.trans (d.et₀ _ (ht ▸ a) r v.1))))
  · exact flat_inj gi (congrArg Prod.fst ((d.et₁ _ a r u.1).symm.trans (e.trans (d.et₁ _ (ht ▸ a) r v.1))))

theorem regularize (cont : Continuous fun z : Box S => (T z.1).map z.2) (d : CollarData T)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (i₀ : IsCircleImmersion (T 0).map) (i₁ : IsCircleImmersion (T 1).map)
    (g₀ : FaceNormal (T 0)) (g₁ : FaceNormal (T 1)) :
    ∃ U : I → Track (flat f) (flat g), U 0 = T 0 ∧ U 1 = T 1 ∧ RegularFamily U := by
  let a : C(Box S,(X × Raised.Circle) × I) := ⟨_, cont⟩
  obtain ⟨R,oR,eR,sR⟩ := shrink (d.or₀.union d.or₁) (by
    rintro r (rfl|h); exact Or.inl d.mr₀; exact Or.inr (h ▸ d.mr₁))
  obtain ⟨B,oB,eB,sB⟩ := shrink (d.ot₀.union d.ot₁) (by
    rintro r (rfl|h); exact Or.inl d.mt₀; exact Or.inr (h ▸ d.mt₁))
  obtain ⟨R',oR',eR',sR'⟩ := shrink oR eR
  obtain ⟨B',oB',eB',sB'⟩ := shrink oB eB
  let V := zone (S:=S) R B
  let K := zone (S:=S) (closure R) (closure B)
  let V' := zone (S:=S) R' B'
  let K' := zone (S:=S) (closure R') (closure B')
  have opV : IsOpen V := zone_open oR oB
  have opV' : IsOpen V' := zone_open oR' oB'
  have vk : V ⊆ K := zone_mono subset_closure subset_closure
  have v'k' : V' ⊆ K' := zone_mono subset_closure subset_closure
  have k'v : K' ⊆ V := zone_mono sR' sB'
  have kd : K ⊆ zone d.R d.B := zone_mono sR sB
  have iV := interior_maximal vk opV
  have iV' := interior_maximal v'k' opV'
  have iz (z : Box S) (hz : z ∉ V') : ((𝓡∂ 1).prod (cyl 2)).IsInteriorPoint z ∧
      raisedTrackModel.IsInteriorPoint (a z) := by
    have hr : z.1 ∉ ends := fun h => hz (Or.inl (eR' h))
    have ht : z.2.2 ∉ ends := fun h => hz (Or.inr (eB' h))
    have t := strict_of_not_end ht
    exact ⟨box_int hr ht,target_interior ((T z.1).interior z.2.1 z.2.2 t.1 t.2)⟩
  have ctrl (z : Box S) : (z,a z) ∈ safe V' := by
    by_cases h : z ∈ V'
    · exact Or.inl h
    · have t := strict_of_not_end (fun ht => h (Or.inr (eB' ht)))
      exact Or.inr ((T z.1).interior z.2.1 z.2.2 t.1 t.2)
  obtain ⟨b,sb,eb,cb⟩ := External.relative_smoothing ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel
    a K (zone d.R d.B) (safe V') (zone_closed isClosed_closure isClosed_closure)
    (zone_open (d.or₀.union d.or₁) (d.ot₀.union d.ot₁)) kd (smooth_zone T d sf sg i₀ i₁)
    (show IsOpen (safe (X:=X × Raised.Circle) V') from (opV'.preimage continuous_fst).union (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))) ctrl (fun z n => iz z (fun h => n (iV (k'v (v'k' h)))))
  have mid (z : I × (S × I) × (S × I)) (hu : (z.1,z.2.1) ∈ V) (hv : (z.1,z.2.2) ∈ V)
      (n : z.2.1 ≠ z.2.2) (e : b (z.1,z.2.1) = b (z.1,z.2.2)) :
      NormalSurjective pairModel raisedTrackModel (fun w => b (z.1,w.1)) (fun w => b (z.1,w.2)) z.2 := by
    have ea := (eb (vk hu)).symm.trans (e.trans (eb (vk hv)))
    have h := fixed_normal T d fi gi g₀ g₁ z.1 z.2.1 z.2.2 (kd (vk hu)) (kd (vk hv)) n ea
    have h₁ : (fun w : (S × I) × (S × I) => b (z.1,w.1)) =ᶠ[𝓝 z.2] (fun w => a (z.1,w.1)) := by
      filter_upwards [(opV.preimage (continuous_const.prodMk continuous_fst)).mem_nhds hu] with w hw using eb (vk hw)
    have h₂ : (fun w : (S × I) × (S × I) => b (z.1,w.2)) =ᶠ[𝓝 z.2] (fun w => a (z.1,w.2)) := by
      filter_upwards [(opV.preimage (continuous_const.prodMk continuous_snd)).mem_nhds hv] with w hw using eb (vk hw)
    unfold NormalSurjective
    rw [h₁.mfderiv_eq (I:=pairModel) (I':=raisedTrackModel),h₂.mfderiv_eq (I:=pairModel) (I':=raisedTrackModel)]
    exact h
  obtain ⟨c,sc,ec,cc,rc⟩ := External.relative_two_point (cyl 2) raisedTrackModel
    b K' V (safe V') sb (zone_closed isClosed_closure isClosed_closure) opV k'v
    (show IsOpen (safe (X:=X × Raised.Circle) V') from (opV'.preimage continuous_fst).union (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))) cb (fun z n => by
      have hv : z ∉ V' := fun h => n (iV' h)
      exact ⟨(iz z hv).1,target_interior ((cb z).resolve_left hv)⟩)
    (fun z _ _ => mid z)
  have ca {z : Box S} (hz : z ∈ V') : c z = a z :=
    (ec (v'k' hz)).trans (eb (vk (k'v (v'k' hz))))
  let U (r : I) : Track (flat f) (flat g) :=
    { map := FamilyLocus.slice c r
      bottom := by
        filter_upwards [oB'.mem_nhds (eB' (Or.inl rfl)),(T r).bottom] with t ht h₀ k
        exact (ca (z:=(r,k,t)) (Or.inr ht)).trans (h₀ k)
      top := by
        filter_upwards [oB'.mem_nhds (eB' (Or.inr rfl)),(T r).top] with t ht h₁ k
        exact (ca (z:=(r,k,t)) (Or.inr ht)).trans (h₁ k)
      interior := by
        intro k t lo hi
        by_cases h : (r,k,t) ∈ V'
        · change 0 < (c (r,k,t)).2 ∧ (c (r,k,t)).2 < 1
          rw [ca h]
          exact (T r).interior _ _ lo hi
        · exact (cc (r,k,t)).resolve_left h }
  have same (r : I) (hr : r ∈ R') : U r = T r := by
    have eq : (U r).map = (T r).map := ContinuousMap.ext fun k => ca (z:=(r,k)) (Or.inl hr)
    cases h₁ : U r; cases h₂ : T r; rw [h₁,h₂] at eq; cases eq; rfl
  have s₀ := same 0 (eR' (Or.inl rfl))
  have s₁ := same 1 (eR' (Or.inr rfl))
  refine ⟨U,s₀,s₁,sc,?_⟩
  intro z n e lo hi
  have hl := double_times (U z.1) (flat_inj fi) (flat_inj gi) n e
  have hr := double_times (U z.1) (flat_inj fi) (flat_inj gi) n.symm e.symm
  exact rc z lo hi n (cylInterior _ hl) (cylInterior _ hr)
    (target_interior ((U z.1).interior _ _ hl.1 hl.2)) e

end SurfaceConcordance.Qiao.Full
