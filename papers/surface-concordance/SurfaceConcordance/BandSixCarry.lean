import SurfaceConcordance.BandSixHomotopy

/-! Transport of the actual strips, based representatives and detector
by a single ambient homeomorphism. No smoothness of that homeomorphism
and no choice of a path back to the old basepoint are needed. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [TopologicalSpace S]

variable (h : N ≃ₜ N)

/-- The inverse on loops is based at the moved point. -/
def move_back (x : N) : FundamentalGroup N (h x) →* FundamentalGroup N x :=
  FundamentalGroup.mapOfEq (homeoMap h.symm) (h.symm_apply_apply x)

theorem move_back_map (x : N) (g : FundamentalGroup N x) :
    move_back h x (FundamentalGroup.map (homeoMap h) x g) = g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e : g = FundamentalGroup.fromPath ⟦γ⟧ := End.ext hγ.symm
  rw [e,move_back,FundamentalGroup.mapOfEq_apply]
  apply End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact h.symm_apply_apply (γ t)

theorem move_sub (f : C(S,N)) (s : S) :
    ∀ g ∈ baseGroup f s, FundamentalGroup.map (homeoMap h) (f s) g ∈
      baseGroup ((homeoMap h).comp f) s := by
  rintro _ ⟨k,rfl⟩
  refine ⟨k,?_⟩
  rw [bare,bare,Qiao.map_comp]

theorem move_back_sub (f : C(S,N)) (s : S) :
    ∀ g ∈ baseGroup ((homeoMap h).comp f) s, move_back h (f s) g ∈ baseGroup f s := by
  rintro _ ⟨k,rfl⟩
  refine ⟨k,?_⟩
  rw [bare,bare,Qiao.map_comp,move_back_map]

theorem move_based_core {b : Cylinder → N} {f : C(S,N)} {s : S}
    {t : FundamentalGroup N (f s)} (core : Separation.basedCore b f s t) :
    Separation.basedCore (h ∘ b) ((homeoMap h).comp f) s
      (FundamentalGroup.map (homeoMap h) (f s) t) := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  let R := r.map h.continuous
  let D := c.map h.continuous
  refine ⟨z,η,R,D,fun _ => congrArg h (hr _),fun _ => congrArg h (hc _),?_⟩
  let j := ((Path.refl (f s)).trans (η.map f.continuous)).trans r
  let k := ((Path.refl (h (f s))).trans (η.map ((homeoMap h).comp f).continuous)).trans R
  let U := homeoMap h
  have pk : ∀ u, U (j u) = k u :=
    trans_proj U (l:=r) (n:=R) (trans_proj U (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)
  change FundamentalGroup.map U (f s) (basedLoop (j.trans c) j) = basedLoop (k.trans D) k
  rw [map_loop]
  exact loop_ext rfl (trans_proj U (l:=c) (n:=D) pk (fun _ => rfl)) pk

theorem move_surface (f : C(S,N)) (ef : IsClosedEmbedding f) (coll : HasBicollar f)
    (conn : IsPathConnected (range f)ᶜ) :
    let f' := (homeoMap h).comp f
    IsClosedEmbedding f' ∧ HasBicollar f' ∧ IsPathConnected (range f')ᶜ := by
  obtain ⟨V,op,v,b,eb,zero⟩ := coll
  refine ⟨h.isClosedEmbedding.comp ef,⟨V,op,v,(homeoMap h).comp b,h.isOpenEmbedding.comp eb,
    fun z => congrArg h (zero z)⟩,?_⟩
  change IsPathConnected (range (h ∘ f))ᶜ
  rw [Set.range_comp,← Set.image_compl_eq h.bijective]
  exact conn.image h.continuous

/-- Simultaneous transport of every geometric and group-theoretic clause
after the detector in `strip_surfaces`, including the given based cores. -/
theorem move_data (f : C(S,N)) (s : S) (Z : Set N) (c : C(Cycle,S))
    (b : ℕ → Cylinder → N) (t : ℕ → FundamentalGroup N (f s))
    (χ : FundamentalGroup N (f s) →* DihedralGroup 0)
    (inj : ∀ z, Function.Injective (FundamentalGroup.map f z))
    (hz : IsClosed Z) (base : f s ∈ interior Z) (ec : IsClosedEmbedding c)
    (ess : ∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
      k = 0)
    (dis : ∀ n, Disjoint (b n '' strip) Z)
    (cont : ∀ n, ContinuousOn (b n) strip)
    (fib : ∀ n, ∀ x ∈ strip, ∀ y ∈ strip, b n x = b n y ↔ y = x ∨ y = twist x)
    (seam : ∀ n, ∀ x ∈ strip, b n x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1)
    (rim : ∀ n, b n '' strip ∩ range f = range (f.comp c))
    (core : ∀ n, Separation.basedCore (b n) f s (t n))
    (ker : baseGroup f s ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (sq : ∀ n, t n ^ 2 ∈ baseGroup f s)
    (outside : ∀ n, t n ∉ baseGroup f s)
    (distinct : Function.Injective (fun n => label (baseGroup f s) (t n))) :
    let f' := (homeoMap h).comp f
    let Z' := h '' Z
    let b' := fun n => h ∘ b n
    let t' := fun n => FundamentalGroup.map (homeoMap h) (f s) (t n)
    (∀ z, Function.Injective (FundamentalGroup.map f' z)) ∧
    ∃ χ' : FundamentalGroup N (f' s) →* DihedralGroup 0,
      IsClosed Z' ∧ f' s ∈ interior Z' ∧ IsClosedEmbedding c ∧
      (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
        k = 0) ∧
      (∀ n, Disjoint (b' n '' strip) Z') ∧
      (∀ n, ContinuousOn (b' n) strip) ∧
      (∀ n, ∀ x ∈ strip, ∀ y ∈ strip, b' n x = b' n y ↔ y = x ∨ y = twist x) ∧
      (∀ n, ∀ x ∈ strip, b' n x ∈ range f' ↔ x.2 = -1 ∨ x.2 = 1) ∧
      (∀ n, b' n '' strip ∩ range f' = range (f'.comp c)) ∧
      (∀ n, Separation.basedCore (b' n) f' s (t' n)) ∧
      baseGroup f' s ≤ χ'.ker ∧
      (∀ n, χ' (t' n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
      (∀ n, t' n ^ 2 ∈ baseGroup f' s) ∧
      (∀ n, t' n ∉ baseGroup f' s) ∧
      Function.Injective (fun n => label (baseGroup f' s) (t' n)) := by
  refine ⟨?_,χ.comp (move_back h (f s)),h.isClosedMap Z hz,?_,ec,ess,?_,
    fun n => h.continuous.comp_continuousOn (cont n),
    fun n x hx y hy => h.injective.eq_iff.trans (fib n x hx y hy),?_,?_,
    fun n => move_based_core h (core n),fun _ g => ker (move_back_sub h f s _ g),
    ?_,?_,?_,?_⟩
  · intro z a d e
    rw [Qiao.map_comp,Qiao.map_comp] at e
    exact inj z ((show Function.LeftInverse (move_back h (f z))
      (FundamentalGroup.map (homeoMap h) (f z)) from move_back_map h (f z)).injective e)
  · rw [← h.image_interior]
    exact mem_image_of_mem h base
  · intro n
    rw [Set.image_comp]
    exact Set.disjoint_image_of_injective h.injective (dis n)
  · intro n x hx
    change h (b n x) ∈ range (h ∘ f) ↔ _
    refine Iff.trans ?_ (seam n x hx)
    constructor
    · rintro ⟨z,e⟩
      exact ⟨z,h.injective e⟩
    · rintro ⟨z,e⟩
      exact ⟨z,congrArg h e⟩
  · intro n
    change (h ∘ b n) '' strip ∩ range (h ∘ f) = range (h ∘ (f.comp c))
    rw [Set.image_comp,Set.range_comp,← Set.image_inter h.injective,rim,Set.range_comp]
  · intro n
    exact (congrArg χ (move_back_map h (f s) (t n))).trans (refl n)
  · intro n
    rw [← map_pow]
    exact move_sub h f s _ (sq n)
  · intro n e
    have q := move_back_sub h f s _ e
    rw [move_back_map] at q
    exact outside n q
  · intro i j e
    have q := congrArg (Qiao.onLabel _ _ (move_back h (f s)) (move_back_sub h f s)) e
    change label (baseGroup f s) (move_back h (f s) (FundamentalGroup.map (homeoMap h) (f s) (t i))) =
      label _ (move_back h (f s) (FundamentalGroup.map (homeoMap h) (f s) (t j))) at q
    rw [move_back_map,move_back_map] at q
    exact distinct q

end SurfaceConcordance.GraphBuild.Cyclic
