import SurfaceConcordance.BandSixCollar
import SurfaceConcordance.QiaoProduct

/-! Keep the actual prescribed radial path, including its approach in the
surface. Unwrap the sheared band in N × ℝ to prove zero winding. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

open CategoryTheory

abbrev foot : C(N × ℝ,N) := ContinuousMap.fst
abbrev turn : C(N × ℝ,N × Ang) := Raised.productProjection (ContinuousMap.id N)
abbrev zeroIn (N : Type*) [TopologicalSpace N] : C(N,N × Ang) :=
  zero (ContinuousMap.id N)

abbrev baseGroup (f : C(S,N)) (s : S) := surfaceImage f s (Path.refl (f s))
abbrev basedCore (b : Cylinder → N) (f : C(S,N)) (s : S) (t : FundamentalGroup N (f s)) :=
  IsCore foot b (ContinuousMap.id N) f s (Path.refl (f s)) t

theorem map_loop {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (p : C(U,V)) {x y : U} (u v : Path x y) :
    FundamentalGroup.map p x (basedLoop u v) =
      basedLoop (u.map p.continuous) (v.map p.continuous) := by
  apply End.ext
  change (FundamentalGroupoid.map p).map (FundamentalGroupoid.fromPath ⟦u⟧ ≫
    inv (FundamentalGroupoid.fromPath ⟦v⟧)) = _
  rw [Functor.map_comp,Functor.map_inv]
  rfl

theorem loop_ext {U : Type*} [TopologicalSpace U] {x y z : U}
    {u v : Path x y} {a b : Path x z}
    (e : y = z) (p : ∀ i, u i = a i) (q : ∀ i, v i = b i) :
    basedLoop u v = basedLoop a b := by
  subst z
  rw [show u = a from Path.ext (funext p),show v = b from Path.ext (funext q)]

theorem retract {A : Type*} [TopologicalSpace A] [Zero A] (x : N) (g : FundamentalGroup N x) :
    FundamentalGroup.map (ContinuousMap.fst : C(N × A,N)) (x,0)
      (FundamentalGroup.map (⟨fun y => (y,0),continuous_id.prodMk continuous_const⟩ : C(N,N × A)) x g)
      = g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e : FundamentalGroup.fromPath ⟦γ⟧ = g := End.ext hγ
  subst g
  rfl

theorem no_winding (x : N) (g : FundamentalGroup (N × ℝ) (x,0)) :
    FundamentalGroup.map turn (x,0) g =
      FundamentalGroup.map (zeroIn N) x (FundamentalGroup.map foot (x,0) g) := by
  obtain ⟨a,rfl⟩ := Qiao.zeroReal_surjective x g
  have e : FundamentalGroup.map foot (x,0) (FundamentalGroup.map (Qiao.zeroReal N) x a) = a :=
    retract (A:=ℝ) x a
  rw [e]
  exact (Qiao.map_comp (Qiao.zeroReal N) turn x a).symm

variable (H : C(N,ℝ)) (n : ℕ) {f : C(S,N)} {s : S} {b : Cylinder → N}
   {t : FundamentalGroup N (f s)}

def realGraph : C(N,N × ℝ) := ⟨fun x => (x,height n-H x),continuous_id.prodMk
    (continuous_const.sub H.continuous)⟩

theorem wrap (x : N) : turn (realGraph H n x) = tube H n (x,0) := by
  rw [tube_formula,tubeHeight,level,radius.zero,add_zero]
  rfl

theorem core_zero (core : basedCore b f s t)
    (flatH : ∀ p ∈ b '' strip ∩ range f, H p = height n) :
    IsCore (tube H n) b (ContinuousMap.id _) (zero f) s (Path.refl (zero f s))
      (FundamentalGroup.map (zeroIn N) (f s) t) := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  have edge : f z = b (0,1) := by simpa using r.source.symm.trans (hr 0)
  have iz : H (f z) = height n := by
    apply flatH _ ⟨_,mem_range_self _⟩
    exact ⟨(0,1),⟨mem_univ _,by norm_num,le_rfl⟩,edge.symm⟩
  let G := realGraph H n
  have eq : (f z,(0:ℝ)) = G (f z) := Prod.ext rfl (by
    change 0 = height n - H (f z)
    rw [iz,sub_self])
  let R : Path (f z,(0:ℝ)) (G (b (0,0))) := (r.map G.continuous).cast eq rfl
  let D : Path (G (b (0,0))) (G (b (0,0))) := c.map G.continuous
  let a := (Path.refl (f s)).trans (η.map f.continuous)
  let j := ((Path.refl (f s,(0:ℝ))).trans (η.map ((Qiao.zeroReal N).comp f).continuous)).trans R
  have pj : j.map foot.continuous = a.trans r := by
    apply Path.ext
    exact funext (trans_proj foot (k:=_) (l:=R) (m:=a) (n:=r)
      (trans_proj foot (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl))
  have pc : (j.trans D).map foot.continuous = (a.trans r).trans c := by
    apply Path.ext
    exact funext (trans_proj foot (k:=j) (l:=D) (m:=a.trans r) (n:=c)
      (fun u => congrArg (fun l : Path _ _ => l u) pj) (fun _ => rfl))
  have nor := no_winding (f s) (basedLoop (j.trans D) j)
  rw [map_loop,map_loop,pc,pj] at nor
  have en := wrap H n (b (0,0))
  let R' : Path (zero f z) (tube H n (b (0,0),0)) := (R.map turn.continuous).cast rfl en.symm
  let D' : Path (tube H n (b (0,0),0)) (tube H n (b (0,0),0)) :=
    (D.map turn.continuous).cast en.symm en.symm
  refine ⟨z,η,R',D',?_,?_,?_⟩
  · intro u
    exact (congrArg (turn ∘ G) (hr u)).trans (wrap _ _ _)
  · intro u
    exact (congrArg (turn ∘ G) (hc u)).trans (wrap _ _ _)
  let k := ((Path.refl (zero f s)).trans (η.map (zero f).continuous)).trans R'
  have pk : ∀ u, turn (j u) = k u :=
    trans_proj turn (l:=R) (n:=R') (trans_proj turn (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)
  have pkc : ∀ u, turn ((j.trans D) u) = (k.trans D') u :=
    trans_proj turn pk (fun _ => rfl)
  refine nor.symm.trans ?_
  exact loop_ext (u:=(j.trans D).map turn.continuous) (v:=j.map turn.continuous)
    (a:=k.trans D') (b:=k) en pkc pk

end SurfaceConcordance.GraphBuild.Separation

