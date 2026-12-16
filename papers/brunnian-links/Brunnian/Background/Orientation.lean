module

public import Brunnian.Background.Derivative
public import Brunnian.Partner.Openness
public import Brunnian.Finite.Proper

/-!
# Orientation under embeddings and coverings

We pull a volume form back by a continuous choice of differential. On an
interior neighborhood the local inverse lifts every velocity of the target.
This proves nonvanishing without fixing an extension off the submanifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology Filter

variable {X Y U W : Region} {x w : V} {f : V → V} {L : V →L[ℝ] V}

theorem DifferentialAt.lift (h : DifferentialAt f X x L) (hx : x ∈ X ∩ U)
    (d : IsDiff f (X ∩ U) (Y ∩ W)) (ho : IsOpen W) (hw : Velocity Y (f x) w) :
    ∃ v, Velocity X x v ∧ L v = w := by
  obtain ⟨γ,hγ,hd,hm⟩ := hw
  obtain ⟨g,hg,hl,hr⟩ := d.inverse_exists
  obtain ⟨A,_,a⟩ := hg.smooth.differential
  have hy : γ 0 ∈ Y ∩ W := hγ.symm ▸ d.maps hx
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Y ∩ W :=
    hm.and (hd.continuousAt.preimage_mem_nhds (ho.mem_nhds hy.2))
  have dg := a _ hy γ rfl hd hmem
  have hx' : (g ∘ γ) 0 = x := (congrArg g hγ).trans (hl hx)
  have hm' : ∀ᶠ t in 𝓝 (0 : ℝ), (g ∘ γ) t ∈ X := hmem.mono fun _ ht => (hg.maps ht).1
  refine ⟨_,⟨_,hx',dg,hm'⟩,(h _ hx' dg hm').unique (hd.congr_of_eventuallyEq ?_)⟩
  exact hmem.mono fun _ ht => hr ht

theorem form_expansion (a : AlternatingMap ℝ V ℝ (Fin 4)) (v : Fin 4 → V) :
    a v = ∑ r : Fin 4 → Fin 10, (∏ i, v i (r i)) • a (fun i => Pi.basisFun ℝ _ (r i)) := by
  let b := Pi.basisFun ℝ (Fin 10)
  have e (i : Fin 4) : v i = ∑ j, v i j • b j := by
    simpa only [b,Pi.basisFun_repr] using (b.sum_repr (v i)).symm
  calc
    a v = a.toMultilinearMap (fun i => ∑ j, v i j • b j) := congrArg a (funext e)
    _ = _ := by
      rw [MultilinearMap.map_sum _ (α := fun _ => Fin 10) (fun i j => v i j • b j)]
      apply Finset.sum_congr rfl
      intro r _
      exact a.toMultilinearMap.map_smul_univ (fun i => v i (r i)) (fun i => b (r i))

theorem Orientation.continuous_eval (ω : Orientation Y)
    (hf : ContinuousOn f (int4 X)) (hm : MapsTo f (int4 X) (int4 Y))
    (g : Fin 4 → V → V) (hg : ∀ i, ContinuousOn (g i) (int4 X)) :
    ContinuousOn (fun x => ω.volume (f x) (fun i => g i x)) (int4 X) := by
  simp_rw [form_expansion (ω.volume _) (fun i => g i _)]
  refine continuousOn_finsetSum _ fun r _ => ?_
  have h : ContinuousOn (fun x => ∏ i, g i x (r i)) (int4 X) :=
    continuousOn_finsetProd _ fun i _ => (continuous_apply (r i)).comp_continuousOn (hg i)
  exact h.smul ((ω.continuous (fun i => Pi.basisFun ℝ _ (r i))).comp hf hm)

theorem Orientable.of_local (o : Orientable Y) (hf : SmoothOn f X)
    (hm : MapsTo f (int4 X) (int4 Y))
    (loc : ∀ x ∈ int4 X, ∃ U W : Region, x ∈ U ∧ IsOpen W ∧ IsDiff f (X ∩ U) (Y ∩ W)) :
    Orientable X := by
  obtain ⟨ω⟩ := o
  obtain ⟨A,hA,a⟩ := hf.differential
  refine ⟨⟨fun x => (ω.volume (f x)).compLinearMap (A x).toLinearMap,?_,?_⟩⟩
  · intro v
    exact ω.continuous_eval (hf.continuousOn.mono inside_subset) hm (fun i x => A x (v i))
      (fun i => (hA.mono inside_subset).clm_apply continuousOn_const)
  · intro x hx
    obtain ⟨U,W,hu,ho,d⟩ := loc x hx
    obtain ⟨w,hw,nz⟩ := ω.nonzero _ (hm hx)
    choose v hv he using fun i => (a x hx.1).lift ⟨hx.1,hu⟩ d ho (hw i)
    refine ⟨v,hv,?_⟩
    change ω.volume (f x) (fun i => A x (v i)) ≠ 0
    rw [funext he]
    exact nz

theorem LocalDiffOn.orient (h : LocalDiffOn f X Y) (o : Orientable Y) : Orientable X := by
  refine o.of_local h.smooth (fun _ hx => (h.inside_iff hx.1).mpr hx) ?_
  intro x hx
  obtain ⟨U,W,_,hw,hu,d⟩ := h _ hx.1
  exact ⟨U,W,hu,hw,d⟩

theorem Emb.orient {A B : Four} (i : Emb A B) (o : Orientable B.pts) : Orientable A.pts := by
  obtain ⟨U,_,hu⟩ := Partner.relative_inside Subset.rfl A.manifold
  obtain ⟨W,hw,e⟩ := i.emb.open_inside B.manifold
  refine o.of_local i.emb.smooth i.maps_inside (fun x hx =>
    ⟨U,W,(hu.le hx).2,hw,i.emb.on_image inter_subset_left ?_⟩)
  rwa [← hu]

end Brunnian
