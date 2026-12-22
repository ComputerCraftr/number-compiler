theory Double_Reverse_Seed196_Physical_Admission
  imports Double_Reverse_Seed196_Physical_Refinement.Double_Reverse_Seed196_Physical_Refinement
begin

text \<open>For a stable right pass, the parity of the next driver digit
is the carry emitted by the first aperture digit. This derives the admission
bit from the physical row.\<close>

lemma seed196_driver_parity_admits:
  assumes dec: "reflected_decimal w" and pos: "0 < base" and room: "base < length w"
    and stable: "length (reflected_physical_word 2 w) = length w"
  shows "(rev (reflected_physical_word 2 w) ! (base-1)) mod 2 = threshold5_digit (w ! base)"
proof -
  have range: "base-1+1 < length w" using pos room by arith
  note window = aperture_physical_right_window[OF dec range stable]
  have head: "rev (reflected_physical_word 2 w) ! (base-1) =
    aperture_carry (w ! (base-1)) (w ! base)"
    using arg_cong[where f=hd, OF window] pos room stable
    by (simp add: hd_drop_conv_nth aperture_row_def)
  show ?thesis unfolding head aperture_growing_first_digit
    by (simp add: threshold5_digit_def)
qed

lemma aperture_left_head:
  assumes "ds \<noteq> []"
  shows "hd (aperture_row ds inlet False) = aperture_carry (hd ds) inlet"
proof -
  have pos: "0 < length ds" using assms by simp
  have idx: "[0..<length ds] ! 0 = 0" using pos by simp
  have ne: "aperture_row ds inlet False \<noteq> []" using pos by (simp add: aperture_row_def)
  show ?thesis
    apply (subst hd_conv_nth[OF ne])
    apply (subst hd_conv_nth[OF assms])
    unfolding aperture_row_def
    by (subst nth_map) (use pos in simp, simp only: idx if_False if_True refl)
qed

lemma aperture_physical_port_admission:
  assumes dec: "reflected_decimal w0" "reflected_decimal w1"
    and row: "w1 = reflected_physical_word 2 w0"
    and positive: "0 < base" "0 < width"
    and room: "base+width \<le> length w0" "base+width < length w1"
    and stable: "length (reflected_physical_word 2 w1) = length w1"
  defines "ds \<equiv> take width (drop base (rev w0))"
    and "a \<equiv> threshold5_digit ((rev w0) ! (base-1))"
    and "b \<equiv> (rev (reflected_physical_word 2 w1) ! (base-1)) mod 2"
  shows "aperture_port_admitted ds (a,b,c,d)"
proof -
  have nonempty: "ds \<noteq> []" using positive room unfolding ds_def by simp
  have h: "take width (drop base w1) = aperture_row ds (5*a) False"
    using aperture_physical_left_window[OF dec(1) positive(1) room(1)] row room(2)
    unfolding ds_def a_def by (simp add: aperture_inlet_normalize[symmetric])
  have head: "hd (take width (drop base w1)) = w1 ! base"
    using positive room by (simp add: hd_drop_conv_nth)
  have parity: "b = threshold5_digit (w1 ! base)"
    unfolding b_def by (rule seed196_driver_parity_admits[OF dec(2) positive(1) _ stable])
      (use room in arith)
  have "hd (take width (drop base w1)) = aperture_carry (hd ds) (5*a)"
    using arg_cong[where f=hd, OF h] aperture_left_head[OF nonempty] by simp
  then show ?thesis using head parity nonempty
    by (simp add: aperture_port_admitted_def)
qed

text \<open>The periodic source word below is supplied by the certified
cut-151 future theorem. Its offset 11 corresponds to tick 3016.\<close>

lemma seed196_driver_from_certified_word:
  assumes source: "\<And>k. rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) k = rs ! (k mod 384)"
  shows "seed196_physical_driver block j = rs ! ((11+4*block+j) mod 384)"
  using source[of "11+4*block+j"]
  unfolding seed196_driver_source by (simp add: add.assoc)

definition seed196_word_port :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat" where
  "seed196_word_port rs block =
    (threshold5_digit (rs ! ((11+4*block) mod 384)),
      rs ! ((13+4*block) mod 384) mod 2,
      threshold5_digit (rs ! ((13+4*block) mod 384)),
      rs ! ((14+4*block) mod 384) mod 5)"

lemma seed196_port_from_certified_word:
  assumes source: "\<And>k. rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) k = rs ! (k mod 384)"
  shows "seed196_physical_port block = seed196_word_port rs block"
  unfolding seed196_physical_port_def seed196_word_port_def
  using seed196_driver_from_certified_word[OF source, of block 0]
    seed196_driver_from_certified_word[OF source, of block 2]
    seed196_driver_from_certified_word[OF source, of block 3]
  by (simp add: add.assoc add.commute add.left_commute)

definition seed196_block_row :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "seed196_block_row block j = (reflected_physical_word 2 ^^ j) (seed196_152_row block)"

lemma seed196_block_row_physical:
  "seed196_block_row block j =
    (reflected_physical_word 2 ^^ (3016+4*block+j)) [6,9,1]"
proof -
  have tick: "3016+4*block+j = j+(3016+4*block)" by arith
  show ?thesis unfolding seed196_block_row_def seed196_152_row_def
    by (simp only: tick funpow_add comp_apply)
qed

lemma seed196_driver_block_row:
  "seed196_physical_driver block j = rail_digit True 151 (seed196_block_row block j) j"
  unfolding seed196_physical_driver_def seed196_block_row_physical by simp

lemma seed196_driver_block_inlets:
  "seed196_physical_driver block 0 = rev (seed196_block_row block 0) ! 150"
  "seed196_physical_driver block 1 = seed196_block_row block 1 ! 150"
  "seed196_physical_driver block 2 = rev (seed196_block_row block 2) ! 150"
  "seed196_physical_driver block 3 = seed196_block_row block 3 ! 150"
  by (simp_all add: seed196_driver_block_row rail_digit_def)

lemma seed196_block_row_suc:
  "seed196_block_row block (Suc j) = reflected_physical_word 2 (seed196_block_row block j)"
  by (simp add: seed196_block_row_def funpow_Suc_right)

local_setup \<open>fn lthy =>
  let
    val future = @{thm seed196_cut151_future} RS @{thm conjunct2}
    val driver = @{thm seed196_driver_from_certified_word} OF [future]
    val port = @{thm seed196_port_from_certified_word} OF [future]
    val _ = if null (Thm_Deps.all_oracles [driver,port]) andalso
      not (Thm_Deps.has_skip_proof [driver,port]) then () else error "Untrusted source ports"
    val (_,l1) = Local_Theory.note ((@{binding seed196_certified_driver}, []), [driver]) lthy
    val (_,l2) = Local_Theory.note ((@{binding seed196_certified_port}, []), [port]) l1
  in l2 end
\<close>

ML \<open>
 val checked = @{thms seed196_driver_parity_admits aperture_physical_port_admission seed196_driver_block_inlets seed196_block_row_suc seed196_certified_driver seed196_certified_port};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted driver admission";
\<close>
end
