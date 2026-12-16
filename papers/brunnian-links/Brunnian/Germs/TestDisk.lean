module

public import Brunnian.Germs.Ambient

/-!
# Independence of the ambient test disk

Compare two disk parametrizations after shrinking into the open tube.
A possible reflection from the parametrized disk theorem is absorbed
in the common source disk of the two tube maps. The same comparison
therefore works for every test disk and every ambient orientation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Disks SurgeryOrientation NormalChart
open scoped ContDiff

variable {X : Four} {A : Region} {a b c d : V → V} {K L : Tubed X}

def shrinkDisk (x : V) := (1 / 2 : ℝ) • x

theorem shrink_emb : IsEmb shrinkDisk (disk 4) (disk 4) :=
  PairMotion.scale (by norm_num) (by norm_num)

theorem shrink_into (m : ManifoldDim 4 A) (h : IsEmb a (disk 4) A) :
    IsEmb (a ∘ shrinkDisk) (disk 4) (int4 A) := by
  apply (h.comp shrink_emb).restrict Subset.rfl
  intro x hx
  apply h.maps_inside m
  apply inside_disk_iff.mpr
  refine ⟨(shrink_emb.maps hx).1,?_⟩
  rw [shrinkDisk,squareSum_smul]
  linarith [hx.2]

theorem shrink_inside (h : IsEmb a (disk 4) cap) :
    IsEmb (a ∘ shrinkDisk) (disk 4) (int4 cap) := shrink_into standard_shapes.capMan h

theorem mirror_emb : IsEmb mirror (disk 4) (disk 4) := by
  have h : MapsTo mirror (disk 4) (disk 4) := by
    intro x hx
    refine ⟨fun i hi => ?_,?_⟩
    · simp [mirror,show i ≠ 0 by omega,hx.1 i hi]
    · simpa [mirror,Stereo.sq4] using hx.2
  have s : ContDiff ℝ ∞ mirror := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0 <;> simp [mirror,hi] <;> fun_prop
  exact ⟨h,.of_contDiff s,mirror,fun x _ => mirror_sq x,.of_contDiff s⟩

theorem volume_shrink (Ω : Orientation A) (ha : IsEmb a (disk 4) A) :
    diskVolume Ω (a ∘ shrinkDisk) = (1/2 : ℝ)^4 * diskVolume Ω a := by
  obtain ⟨D,_,u⟩ := ha.smooth.differential
  have d := u 0 zero_disk
  have eq (i : Fin 4) : frame 4 (a ∘ shrinkDisk) i = (1/2 : ℝ) • frame 4 a i := by
    have h : HasDerivAt (fun t : ℝ => shrinkDisk (t • axis i)) ((1/2 : ℝ) • axis i) 0 := by
      have p := ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_smul (1/2 : ℝ)
      rw [one_smul] at p
      exact p
    have z := d _ (by simp [shrinkDisk]) h ((axis_disk i).mono (fun _ hx => shrink_emb.maps hx))
    rw [axes_frame d]
    rw [← map_smul]
    exact z.deriv
  have z : shrinkDisk 0 = 0 := by simp [shrinkDisk]
  rw [diskVolume,diskVolume,comp_apply,z,funext eq,
    (Ω.volume _).map_smul_univ (fun _ => (1/2 : ℝ)) (frame 4 a)]
  simp only [smul_eq_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Passing to a smaller disk or reversing one of its coordinates
keeps the same given ambient motion on the two copies. -/
theorem common_disk_in {k l : V → V} (D : Parametrized) (Y : Four)
    (h : ∃ (a : V → V) (H : Motion true X.pts ∅), IsEmb a (disk 4) Y.pts ∧
      EqOn (H.last ∘ k ∘ a) (l ∘ a) (disk 4))
    (hc : IsEmb c (disk 4) (int4 Y.pts)) :
    ∃ (d : V → V) (H : Motion true X.pts ∅) (G : Motion true Y.pts ∅),
      IsEmb d (disk 4) Y.pts ∧ EqOn (H.last ∘ k ∘ d) (l ∘ d) (disk 4) ∧
        EqOn (G.last ∘ d) c (disk 4) := by
  obtain ⟨a,H,ha,q⟩ := h
  let b := a ∘ shrinkDisk
  have p := D (X := Y) (k := 4) (by decide) (by decide) le_rfl isOpen_univ
  rw [inter_univ] at p
  have move := p Y.connected_inside (a := fun _ : Unit => b) (b := fun _ : Unit => c)
  obtain ⟨_,_,_,F,e⟩ := move (system_one (shrink_into Y.manifold ha)) (system_one hc)
  have hb : IsEmb b (disk 4) Y.pts := ha.comp shrink_emb
  rcases e () with r|⟨_,_,r⟩
  · exact ⟨b,H,F.relax (empty_subset _),hb,fun _ hx => q (shrink_emb.maps hx),r⟩
  · refine ⟨b ∘ mirror,H,F.relax (empty_subset _),hb.comp mirror_emb,
      fun _ hx => q (shrink_emb.maps (mirror_emb.maps hx)),?_⟩
    intro x hx
    change (F.last ∘ b) (mirror x) = c x
    rw [r (mirror_emb.maps hx),comp_apply,mirror_sq]

theorem common_disk (D : Parametrized) (h : SameSense K L)
    (hc : IsEmb c (disk 4) (int4 cap)) :
    ∃ (d : V → V) (H : Motion true X.pts ∅) (G : Motion true cap ∅),
      IsEmb d (disk 4) cap ∧ EqOn (H.last ∘ K.tube ∘ d) (L.tube ∘ d) (disk 4) ∧
        EqOn (G.last ∘ d) c (disk 4) := by
  obtain ⟨B,hB⟩ := model_cap
  have p := common_disk_in (X := X) (k := K.tube) (l := L.tube) (c := c) D B
  rw [hB] at p
  exact p h hc

theorem positive_product_trans {x y z : ℝ} (h : 0 < x*y) (k : 0 < y*z) : 0 < x*z := by
  have p : 0 < x*z*(y*y) := by
    rw [show x*z*(y*y) = x*y*(y*z) by ring]
    exact mul_pos h k
  exact pos_of_mul_pos_left p (mul_self_nonneg _)

/-- The test disk may be chosen in advance. No orientation is required
on the disk itself because the same disk occurs on both sides. -/
theorem common_volume {k l : V → V} (D : Parametrized) (Y : Four)
    (hk : IsEmb k Y.pts X.pts) (hl : IsEmb l Y.pts X.pts)
    (h : ∃ (a : V → V) (H : Motion true X.pts ∅), IsEmb a (disk 4) Y.pts ∧
      EqOn (H.last ∘ k ∘ a) (l ∘ a) (disk 4))
    (Ω : Orientation X.pts) (hc : IsEmb c (disk 4) Y.pts) :
    0 < diskVolume Ω (k ∘ c) * diskVolume Ω (l ∘ c) := by
  obtain ⟨d,H,G,hd,e,q⟩ := common_disk_in D Y h (shrink_into Y.manifold hc)
  have y := volume_motion Ω H (IsEmb.id _) (hk.comp hd) e
  have x := volume_motion Ω G hk hd q
  have z := volume_motion Ω G hl hd q
  rw [mul_comm] at x
  have p := positive_product_trans (positive_product_trans x y) z
  change 0 < diskVolume Ω ((k ∘ c) ∘ shrinkDisk) *
    diskVolume Ω ((l ∘ c) ∘ shrinkDisk) at p
  rw [volume_shrink Ω (hk.comp hc),volume_shrink Ω (hl.comp hc),mul_mul_mul_comm] at p
  exact pos_of_mul_pos_right p (mul_self_nonneg _)

theorem sameSense_volume_any (D : Parametrized) (h : SameSense K L)
    (Ω : Orientation X.pts) (hc : IsEmb c (disk 4) cap) :
    0 < diskVolume Ω (K.tube ∘ c) * diskVolume Ω (L.tube ∘ c) := by
  obtain ⟨B,hB⟩ := model_cap
  have p := common_volume (X := X) (k := K.tube) (l := L.tube) (c := c) D B
  rw [hB] at p
  exact p K.emb L.emb h Ω hc

theorem sameSense_iff_volume (D : Parametrized) (cx : X.Closed) (Ω : Orientation X.pts)
    (hc : IsEmb c (disk 4) cap) :
    SameSense K L ↔ 0 < diskVolume Ω (K.tube ∘ c) * diskVolume Ω (L.tube ∘ c) :=
  ⟨fun h => sameSense_volume_any D h Ω hc,fun p =>
    sameSense_of_sign D hc ⟨Ω.volume,Ω.continuous,Ω.nonzero,p⟩ cx⟩

theorem sameSense_iff_sign_any (D : Parametrized) (hx : X.pts = sphere 4)
    (hc : IsEmb c (disk 4) cap) :
    SameSense K L ↔ SameSign 4 X.pts (K.tube ∘ c) (L.tube ∘ c) := by
  constructor
  · intro h
    obtain ⟨Ω⟩ : Orientable X.pts := by rw [hx]; exact sphere_orientable
    exact ⟨Ω.volume,Ω.continuous,Ω.nonzero,sameSense_volume_any D h Ω hc⟩
  · intro h
    exact sameSense_of_sign D hc h (standard_round_inputs.closed hx)

end Brunnian.Germs
