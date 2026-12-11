import SurfaceConcordance.MoveDomain

/-! Product neighbourhood, change of coordinates, and smooth local inverses. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [ChartedSpace (Euc 4) X]

/-- An ordinary smooth product neighbourhood, in open-line coordinates.
The inverse is used only where it is defined. -/
structure Product (e : C(M × ℝ,X)) where
  op : IsOpenEmbedding e
  smooth : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ e
  m : X → M
  v : X → ℝ
  left : ∀ y, (m (e y),v (e y)) = y
  sm : ∀ y, ContMDiffAt (𝓡 4) (𝓡 3) ∞ m (e y)
  sv : ∀ y, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ v (e y)

variable {e : C(M × ℝ,X)} {b : Cylinder → M} {T O : Set M}

theorem Product.right (d : Product e) (q : M × ℝ) :
    ∀ᶠ x in 𝓝 (e q), e (d.m x,d.v x) = x := by
  filter_upwards [d.op.isOpen_range.mem_nhds (mem_range_self q)] with x hx
  obtain ⟨y,rfl⟩ := hx
  rw [d.left]

namespace Normal
variable (N : Normal b T O) (e : C(M × ℝ,X)) (v : Scale)

def space (z : Chart) := e (N.N ((z.1,N.u z.2.2.1),z.2.1),v z.2.2.2)
def real (z : FourSpace) := N.space e v (z.1,z.2)
def raw (p : Plane × ℝ) := N.N (angular p.1,p.2)
def shift (z : FourSpace) : Plane × ℝ := ((z.1,N.u z.2.2.1),z.2.1)
def restore (p : Plane × ℝ) (t : ℝ) : FourSpace := (p.1.1,p.2,N.u.back p.1.2,v.back t)

theorem rank_germ (z : FourSpace) : RegularAt 3 N.raw (N.shift z) :=
  N.germ (z.1,z.2.2.1) z.2.1

theorem shift_smooth : ContDiff ℝ ∞ N.shift := by
  have hs := N.u.smooth
  unfold shift
  fun_prop

theorem real_eq (z : FourSpace) : N.real e v z = e (N.raw (N.shift z),v z.2.2.2) := rfl

theorem assemble (d : Product e) : Patch.Etale (n:=4) (N.real e v) := by
  have fm : ContMDiff 𝓘(ℝ,FourSpace) (𝓡 3) ∞ (N.raw ∘ N.shift) :=
    fun z => (N.rank_germ z).smooth.comp z (N.shift_smooth.contMDiff _)
  have fv : ContDiff ℝ ∞ (fun z : FourSpace => v z.2.2.2) :=
    v.smooth.comp (by fun_prop)
  refine ⟨d.smooth.comp (fm.prodMk fv.contMDiff),?_⟩
  intro z
  let y := (N.raw (N.shift z),v z.2.2.2)
  obtain ⟨k,hk,k0,r,l⟩ := (N.rank_germ z).inverse
  have m0 : d.m (N.real e v z) = N.raw (N.shift z) := congrArg Prod.fst (d.left y)
  have v0 : d.v (N.real e v z) = v z.2.2.2 := congrArg Prod.snd (d.left y)
  let g := k ∘ d.m
  have g0 : g (N.real e v z) = N.shift z := by unfold g; rw [Function.comp_apply,m0,k0]
  have cg : ContMDiffAt (𝓡 4) 𝓘(ℝ,Plane × ℝ) ∞ g (N.real e v z) :=
    (show ContMDiffAt (𝓡 3) 𝓘(ℝ,Plane × ℝ) ∞ k (d.m (N.real e v z)) from m0.symm ▸ hk).comp _
      (d.sm y)
  have cu : ContDiffAt ℝ ∞ N.u.back (g (N.real e v z)).1.2 := by
    rw [g0]; exact (N.u.localInv _).1
  have cv : ContDiffAt ℝ ∞ v.back (d.v (N.real e v z)) := by
    rw [v0]; exact (v.localInv _).1
  refine ⟨fun x => N.restore v (g x) (d.v x),?_,?_,?_,?_⟩
  · have p := (contMDiffAt_prod_module_iff _).mp cg
    have q := (contMDiffAt_prod_module_iff _).mp p.1
    exact (contMDiffAt_prod_module_iff _).mpr ⟨q.1,
      (contMDiffAt_prod_module_iff _).mpr ⟨p.2,
        (contMDiffAt_prod_module_iff _).mpr ⟨cu.contMDiffAt.comp (N.real e v z) (f:=Prod.snd ∘ Prod.fst ∘ g) q.2,
          cv.contMDiffAt.comp (N.real e v z) (f:=d.v) (d.sv y)⟩⟩⟩
  · change N.restore v (g (N.real e v z)) (d.v (N.real e v z)) = z
    rw [g0,v0]
    simp [shift,restore,Scale.inv]
  · have ru : N.u ∘ N.u.back =ᶠ[𝓝 (g (N.real e v z)).1.2] id := by
      rw [g0]; exact (N.u.localInv _).2
    have rv : v ∘ v.back =ᶠ[𝓝 (d.v (N.real e v z))] id := by
      rw [v0]; exact (v.localInv _).2
    have rk : N.raw ∘ k =ᶠ[𝓝 (d.m (N.real e v z))] id := by rwa [m0]
    filter_upwards [d.right y, (d.sm y).continuousAt.eventually rk,
      (d.sv y).continuousAt.eventually rv,cg.continuousAt.fst.snd.eventually ru]
      with x hx hr hv hu
    change N.real e v (N.restore v (g x) (d.v x)) = x
    have sk : N.shift (N.restore v (g x) (d.v x)) = g x := Prod.ext (Prod.ext rfl hu) rfl
    rw [real_eq,sk]
    exact (congrArg e (Prod.ext hr hv)).trans hx
  · filter_upwards [N.shift_smooth.continuous.continuousAt.eventually l] with w hw
    change N.restore v (k (d.m (N.real e v w))) (d.v (N.real e v w)) = w
    rw [real_eq,show ∀ y, d.m (e y) = y.1 from fun y => congrArg Prod.fst (d.left y),
      show ∀ y, d.v (e y) = y.2 from fun y => congrArg Prod.snd (d.left y)]
    change N.restore v (k (N.raw (N.shift w))) (v w.2.2.2) = w
    rw [show k (N.raw (N.shift w)) = N.shift w from hw]
    simp [shift,restore,Scale.inv]

end Normal
end SurfaceConcordance.Band

