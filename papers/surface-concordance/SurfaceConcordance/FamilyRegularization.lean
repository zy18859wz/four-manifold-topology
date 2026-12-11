import SurfaceConcordance.RelativeCollars
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

theorem regularize_collars (T : I → Track f g)
    (cont : Continuous fun z : Box S => (T z.1).map z.2) (d : CollarData T)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (g₀ : Generic (T 0)) (g₁ : Generic (T 1)) :
    ∃ U : I → Track f g, U 0 = T 0 ∧ U 1 = T 1 ∧ GenericFamily U := by
  let a : C(Box S,X × I) := ⟨_, cont⟩
  obtain ⟨R,oR,eR,sR⟩ := shrink (d.or₀.union d.or₁) d.inR
  obtain ⟨B,oB,eB,sB⟩ := shrink (d.ot₀.union d.ot₁) d.inB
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
      (cyl 4).IsInteriorPoint (a z) := by
    have hr : z.1 ∉ ends := fun h => hz (Or.inl (eR' h))
    have ht : z.2.2 ∉ ends := fun h => hz (Or.inr (eB' h))
    have t := strict_of_not_end ht
    exact ⟨box_int hr ht,cylInterior _ ((T z.1).interior z.2.1 z.2.2 t.1 t.2)⟩
  have ctrl (z : Box S) : (z,a z) ∈ safe V' := by
    by_cases h : z ∈ V'
    · exact Or.inl h
    · have t := strict_of_not_end (fun ht => h (Or.inr (eB' ht)))
      exact Or.inr ((T z.1).interior z.2.1 z.2.2 t.1 t.2)
  obtain ⟨b,sb,eb,cb⟩ := External.relative_smoothing ((𝓡∂ 1).prod (cyl 2)) (cyl 4)
    a K (zone d.R d.B) (safe V') (zone_closed isClosed_closure isClosed_closure)
    (zone_open (d.or₀.union d.or₁) (d.ot₀.union d.ot₁)) kd (d.smooth_on g₀ g₁ sf sg)
    (safe_open opV') ctrl (fun z n => iz z (fun h => n (iV (k'v (v'k' h)))))
  have mid (z : I × (S × I) × (S × I)) (hu : (z.1,z.2.1) ∈ V) (hv : (z.1,z.2.2) ∈ V)
      (n : z.2.1 ≠ z.2.2) (e : b (z.1,z.2.1) = b (z.1,z.2.2)) :
      NormalSurjective pairModel (cyl 4) (fun w => b (z.1,w.1)) (fun w => b (z.1,w.2)) z.2 := by
    have ea := (eb (vk hu)).symm.trans (e.trans (eb (vk hv)))
    have h := d.fixed_regular fi gi g₀ g₁ z.1 z.2.1 z.2.2 (kd (vk hu)) (kd (vk hv)) n ea
    have h₁ : (fun w : (S × I) × (S × I) => b (z.1,w.1)) =ᶠ[𝓝 z.2] (fun w => a (z.1,w.1)) := by
      filter_upwards [(opV.preimage (continuous_const.prodMk continuous_fst)).mem_nhds hu] with w hw using eb (vk hw)
    have h₂ : (fun w : (S × I) × (S × I) => b (z.1,w.2)) =ᶠ[𝓝 z.2] (fun w => a (z.1,w.2)) := by
      filter_upwards [(opV.preimage (continuous_const.prodMk continuous_snd)).mem_nhds hv] with w hw using eb (vk hw)
    unfold NormalSurjective
    rw [h₁.mfderiv_eq (I:=pairModel) (I':=cyl 4),h₂.mfderiv_eq (I:=pairModel) (I':=cyl 4)]
    exact h
  obtain ⟨c,sc,ec,cc,rc⟩ := External.relative_two_point (cyl 2) (cyl 4)
    b K' V (safe V') sb (zone_closed isClosed_closure isClosed_closure) opV k'v
    (safe_open opV') cb (fun z n => by
      have hv : z ∉ V' := fun h => n (iV' h)
      exact ⟨(iz z hv).1,cylInterior _ ((cb z).resolve_left hv)⟩)
    (fun z _ _ => mid z)
  have ca {z : Box S} (hz : z ∈ V') : c z = a z :=
    (ec (v'k' hz)).trans (eb (vk (k'v (v'k' hz))))
  let U (r : I) : Track f g :=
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
  refine ⟨U,s₀,s₁,sc,s₀ ▸ g₀,s₁ ▸ g₁,?_⟩
  intro z n e lo hi
  have hl := double_times (U z.1) fi gi n e
  have hr := double_times (U z.1) fi gi n.symm e.symm
  exact rc z lo hi n (cylInterior _ hl) (cylInterior _ hr)
    (cylInterior _ ((U z.1).interior _ _ hl.1 hl.2)) e
end SurfaceConcordance.Geometric
