import EmbeddedSurfaces.Geometry.RimVerticalMeridianRound
import EmbeddedSurfaces.Geometry.SeedBasedDiskGroup
import EmbeddedSurfaces.Geometry.SeedNormalGerm

/-! A small normal circle beyond the straight end of one disk lies in the
outside common to every preliminary disk replacement. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.VerticalTail
open Rim Rim.VerticalMeridian DiskChart DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (i : Fin g)
local notation "X" => StandardSphere 4
local notation "B" => block i p L
local notation "D" => Tube.framed g p L
local notation "U" => CommonRoof.common p L arcs s
local notation "v" => (s i).d+1

def foot : surface g := (diskAnnulus i p L).symm (1,v)

private theorem centerEq : (D).chart (foot p L arcs s i,0)=B (1,v,0) :=
  ((D).zero _).trans (annulusOfBlock_inverse _ (round_embedding p L g) _ (block_full i p L) (block_meets i p L) (1,v))

/-- For small complex normal vectors the entire round disk lies in the
open part of this chart beyond its modified axial band. -/
theorem tail_radius : ∃ ε : ℝ, 0<ε ∧ ∀ z : ℂ, ‖z‖ < ε →
    ∃ b : Block, (s i).d < b.2.1 ∧ (D).chart (foot p L arcs s i,z) = B b := by
  let W := (B).target ∩ (B).symm ⁻¹' {w : Block | (s i).d < w.2.1}
  have op : IsOpen W := (B).symm.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  let π : C(ℂ,X) := ⟨fun z => (D).chart (foot p L arcs s i,z),(D).continuous_chart.comp (continuous_const.prodMk continuous_id)⟩
  have hz : π 0 ∈ W := by
    change (D).chart (foot p L arcs s i,0) ∈ W
    rw [centerEq]
    exact ⟨(B).map_source (block_full i p L ▸ mem_univ _),by
      change (s i).d < ((B).symm (B (1,v,0))).2.1
      have ew : (B).symm (B (1,v,0))=(1,v,0) := (B).left_inv (block_full i p L ▸ mem_univ _)
      rw [ew]; exact lt_add_one _⟩
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp (op.preimage π.continuous) 0 hz
  refine ⟨ε,hε,fun z h => ?_⟩
  have hw : π z ∈ W := sub (show z ∈ Metric.ball 0 ε by simpa [Metric.mem_ball] using h)
  exact ⟨(B).symm (π z),hw.2,((B).right_inv hw.1).symm⟩

private theorem round_off (z : ℂ) (hz : z ≠ 0) : (D).chart (foot p L arcs s i,z) ∉ range (roundMap p L g) := by
  rintro ⟨y,hy⟩
  exact hz (congrArg Prod.snd (((D).chart.isOpenEmbedding (D).full).injective (((D).zero y).trans hy))).symm

private theorem safe (z : ℂ) (hz : z ≠ 0) (b : Block) (far : (s i).d<b.2.1)
    (eqn : (D).chart (foot p L arcs s i,z)=B b) : (D).chart (foot p L arcs s i,z) ∈ U := by
  have hn : b.2.2 ≠ 0 := fun h => round_off p L arcs s i z hz (eqn ▸ (block_meets i p L b).mpr h)
  exact eqn ▸ CommonRoof.shell_safe p L arcs s i b hn
    ((s i).hr.trans (far.trans_le ((le_abs_self _).trans (le_max_left _ _))))

def Near (ε : ℝ) : Prop := ∀ z : ℂ, ‖z‖<ε → ∃ b : Block, (s i).d<b.2.1 ∧
    (Tube.framed g p L).chart (foot p L arcs s i,z) = block i p L b

attribute [local irreducible] DiskChart.block Tube.framed CommonRoof.common foot

/-- The round, positively parametrized small circle in the common outside. -/
def fiber (ε : ℝ) (near : Near p L arcs s i ε) (δ : ℝ) (hδ : 0<δ) (small : δ<ε) : C(Circle,U) := by
  let f : C(Circle,X) := ⟨fun z => (Tube.framed g p L).chart (foot p L arcs s i,δ • (z:ℂ)),
    (Tube.framed g p L).continuous_chart.comp (continuous_const.prodMk (continuous_subtype_val.const_smul δ))⟩
  suffices safeAt : ∀ z, f z ∈ CommonRoof.common p L arcs s from
    ⟨fun z => ⟨f z,safeAt z⟩,f.continuous.subtype_mk _⟩
  intro z
  obtain ⟨b,far,eqn⟩ := near (δ • (z:ℂ)) (by simpa [norm_smul,abs_of_pos hδ] using small)
  exact safe p L arcs s i (δ • (z:ℂ)) (smul_ne_zero hδ.ne' z.coe_ne_zero) b far eqn

variable (ε : ℝ) (near : Near p L arcs s i ε) (δ : ℝ) (hδ : 0<δ) (small : δ<ε)

private theorem lift_real (a : ℝ) :
    B (1,v,(a:ℂ))=(D).chart (foot p L arcs s i,(a:ℂ)) := by
  have e := centerEq p L arcs s i
  rw [show (0:ℂ)=((0:ℝ):ℂ) from rfl,Tube.framed_real,block_formula,Polar.block_real] at e
  have f := congrArg Prod.fst ((Rim.puncture p L).symm.injOn (by simp) (by simp) e)
  rw [Tube.framed_real,block_formula,Polar.block_real]
  exact congrArg (Rim.puncture p L).symm (Prod.ext f.symm rfl)

private theorem blockCont : Continuous (B : Block → X) :=
  continuousOn_univ.mp (block_full i p L ▸ (B).contMDiffOn_toFun.continuousOn)

private def onShell (u r : ℝ) (hr : 0<r) (ho : (s i).radius < ‖((u,(r:ℂ)):Slice)‖) : U :=
  ⟨B (1,u,(r:ℂ)),CommonRoof.shell_safe p L arcs s i _ (Complex.ofReal_ne_zero.mpr hr.ne') ho⟩

private def joinAxial : Path (CommonRoof.circle p L arcs s i 1)
    (onShell p L arcs s i v (s i).d (s i).hd
      ((s i).hr.trans_le (by simp [Prod.norm_def,abs_of_pos (s i).hd]))) where
  toFun t := onShell p L arcs s i (t.val*v) (s i).d (s i).hd
    ((s i).hr.trans_le (by simp [Prod.norm_def,abs_of_pos (s i).hd]))
  continuous_toFun := by apply Continuous.subtype_mk; apply (blockCont (g:=g) p L i).comp; fun_prop
  source' := by
    apply Subtype.ext
    change B (1,(0:unitInterval).val*v,(((s i).d:ℝ):ℂ)) = B (1,0,(s i).d • ((1:Circle):ℂ))
    simp [Complex.real_smul]
  target' := by apply Subtype.ext; change B (1,(1:unitInterval).val*v,_) = B (1,v,_); simp

private def blend (t : unitInterval) := (1-t.val)*(s i).d+t.val*δ
include hδ in
private theorem blend_pos (t : unitInterval) : 0 < blend arcs s i δ t := by
  by_cases e : t.val=1
  · simpa [blend,e] using hδ
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 e)) (s i).hd)
      (mul_nonneg t.property.1 hδ.le)

private theorem outside (r : ℝ) : (s i).radius < ‖((v,(r:ℂ)):Slice)‖ :=
  (s i).hr.trans (by exact (lt_add_one _).trans_le ((le_abs_self _).trans (le_max_left _ _)))

/-- One explicit whisker in the common outside first travels along the
usual disk whisker, then along the shell, then radially at the straight end. -/
def whisker : Path (CommonRoof.base p L arcs s) (fiber p L arcs s i ε near δ hδ small 1) := by
  let b : Path (onShell p L arcs s i v (s i).d (s i).hd (outside arcs s i _))
      (fiber p L arcs s i ε near δ hδ small 1) := {
    toFun := fun t => onShell p L arcs s i v (blend arcs s i δ t) (blend_pos arcs s i δ hδ t) (outside arcs s i _)
    continuous_toFun := by apply Continuous.subtype_mk; apply (blockCont (g:=g) p L i).comp; dsimp [blend]; fun_prop
    source' := by apply Subtype.ext; simp [onShell,blend]
    target' := by
      apply Subtype.ext
      change B (1,v,((blend arcs s i δ 1:ℝ):ℂ))=(D).chart (foot p L arcs s i,δ • ((1:Circle):ℂ))
      simp [blend,Complex.real_smul,lift_real p L arcs s i] }
  exact ((CommonRoof.whisker p L arcs s i).trans (joinAxial p L arcs s i)).trans b

end EmbeddedSurfaces.Geometry.Seed.VerticalTail
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTail.tail_radius
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTail.whisker
