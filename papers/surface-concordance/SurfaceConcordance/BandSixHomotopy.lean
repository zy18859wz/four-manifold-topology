import SurfaceConcordance.BandSixGraph

/-! Smoothing a pasted band relative to its rim preserves the actual
based representative even if its radius and core both change. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation
open Klein (Ann Mobius rim reflect)
open scoped Classical ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

def sample (p : Cylinder) := reflect.q (toAnn p)

theorem sample_cont : Continuous sample := reflect.continuous_q.comp toAnn_cont

theorem sample_rim : sample (0,1) = Klein.rim 0 := by
  apply congrArg reflect.q
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [toAnn_val (x:=(0,1)) ⟨mem_univ _,by norm_num,le_rfl⟩]
  norm_num

def bandRadius : Path (sample (0,1)) (sample (0,0)) where
  toFun u := sample (0,1-u.val)
  continuous_toFun := sample_cont.comp (by fun_prop)
  source' := by simp
  target' := by simp

def bandTurn : Path (sample (0,0)) (sample (0,0)) where
  toFun u := sample (ang (u.val/2),0)
  continuous_toFun := sample_cont.comp ((ang.continuous.comp (by fun_prop)).prodMk continuous_const)
  source' := by simp [ang]
  target' := by
    have mem : ((0,0) : Cylinder) ∈ strip := ⟨mem_univ _,by norm_num,by norm_num⟩
    have h : ((ang (↑(1:I)/2),0) : Cylinder) = twist (0,0) := by simp [twist,half,ang]
    rw [h]
    exact ((toAnn_fiber _ mem _ (twist_strip _ mem)).mpr (.inr rfl)).symm

theorem based_equiv {x y z z' : N} (a : Path x y)
    (r : Path y z) (c : Path z z) (r' : Path y z') (c' : Path z' z')
    (h : (r.trans (c.trans r.symm)).Homotopic (r'.trans (c'.trans r'.symm))) :
    basedLoop ((a.trans r).trans c) (a.trans r) =
      basedLoop ((a.trans r').trans c') (a.trans r') := by
  have e : arr (r.trans (c.trans r.symm)) = arr (r'.trans (c'.trans r'.symm)) :=
    Quotient.sound h
  have v := congrArg (fun q => arr a ≫ q ≫ inv (arr a)) e
  apply End.ext
  change arr ((a.trans r).trans c) ≫ inv (arr (a.trans r)) =
    arr ((a.trans r').trans c') ≫ inv (arr (a.trans r'))
  simp only [arr_trans,arr_symm,IsIso.inv_comp,Category.assoc] at v ⊢
  exact v

theorem core_after_homotopy {s : S} {t : FundamentalGroup N (f s)} {u v : C(Mobius,N)}
    (H : u.Homotopy v) (fixed : ∀ r, H (r,Klein.rim 0) = u (Klein.rim 0))
    (h : Separation.basedCore (parametrization u) f s t) :
    Separation.basedCore (parametrization v) f s t := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := h
  have eq : f z = u (sample (0,1)) := by
    have hh : r 0 = u (bandRadius 0) := hr 0
    rw [bandRadius.source] at hh
    exact r.source.symm.trans hh
  have eq' : f z = v (sample (0,1)) := by
    rw [eq,sample_rim,← H.apply_one (Klein.rim 0),fixed]
  let R := (bandRadius.map v.continuous).cast eq' rfl
  let D := bandTurn.map v.continuous
  refine ⟨z,η,R,D,fun _ => rfl,fun _ => rfl,?_⟩
  apply based_equiv ((Path.refl (f s)).trans (η.map f.continuous)) r c R D
  let L := bandRadius.trans (bandTurn.trans bandRadius.symm)
  have l : ∀ j, u (L j) = (r.trans (c.trans r.symm)) j :=
    trans_proj u (fun j => (hr j).symm)
      (trans_proj u (fun j => (hc j).symm) (fun _ => (hr _).symm))
  have k : ∀ j, v (L j) = (R.trans (D.trans R.symm)) j :=
    trans_proj v (fun _ => rfl) (trans_proj v (fun _ => rfl) (fun _ => rfl))
  refine ⟨⟨⟨⟨fun p => H (p.1,L p.2),H.continuous.comp
    (continuous_fst.prodMk (L.continuous.comp continuous_snd))⟩,
    fun j => (H.apply_zero _).trans (l j),fun j => (H.apply_one _).trans (k j)⟩,?_⟩⟩
  intro i j hj
  change H (i,L j) = (r.trans (c.trans r.symm)) j
  rw [← l]
  rcases hj with e|e
  · rw [show j = 0 from e,L.source,sample_rim,fixed]
  · rw [show j = 1 from e,L.target,sample_rim,fixed]

end SurfaceConcordance.GraphBuild.Cyclic
