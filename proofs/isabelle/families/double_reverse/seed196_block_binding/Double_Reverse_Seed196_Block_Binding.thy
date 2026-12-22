theory Double_Reverse_Seed196_Block_Binding
  imports Double_Reverse_Seed196_Physical_Growth.Double_Reverse_Seed196_Physical_Growth
begin

text \<open>The aperture at physical block zero and all later blocks must
admit the four-port word carried by the certified cut-151 driver.\<close>

lemma seed196_four_suc: "(4::nat) = Suc 3" by simp

lemma seed196_block_port_admitted:
  "aperture_port_admitted (seed196_152_aperture (seed196_152_row block) 0)
    (seed196_physical_port block)"
proof -
  let ?w0 = "seed196_block_row block 0"
  let ?w1 = "seed196_block_row block 1"
  let ?w2 = "seed196_block_row block 2"
  let ?w3 = "seed196_block_row block 3"
  have dec: "reflected_decimal ?w0" "reflected_decimal ?w1"
    by (rule seed196_block_row_decimal)+
  have row: "?w1 = reflected_physical_word 2 ?w0"
    using seed196_block_row_suc[of block 0] by simp
  have row2: "?w2 = reflected_physical_word 2 ?w1"
    using seed196_block_row_suc[of block 1] by (simp add: numeral_2_eq_2)
  have room: "151+18 \<le> length ?w0" "151+18 < length ?w1"
    using seed196_block_row_width[of block 0] seed196_block_row_width[of block 1] by arith+
  have stable: "length (reflected_physical_word 2 ?w1) = length ?w1"
    using seed196_block_row_lengths(2)[of block] row2 by simp
  have admits: "aperture_port_admitted (take 18 (drop 151 (rev ?w0)))
    (threshold5_digit (rev ?w0 ! 150), (rev ?w2 ! 150) mod 2,
      threshold5_digit (rev ?w2 ! 150), (?w3 ! 150) mod 5)"
    using aperture_physical_port_admission[OF dec row, where base=151 and width=18
      and c="threshold5_digit (rev ?w2 ! 150)" and d="(?w3 ! 150) mod 5"]
      dec row room stable row2 by simp
  show ?thesis using admits
    by (simp only: seed196_physical_port_def seed196_driver_block_inlets
      seed196_152_aperture_def seed196_block_row_def funpow_0 even_zero if_True)
qed

text \<open>The full physical block has two possible external inlets, each
represented by its carry bit. Its port and four emitted digits are the
source-linked cut-151 and cut-152 reads.\<close>

definition seed196_exterior_bit :: "nat \<Rightarrow> nat" where
  "seed196_exterior_bit block = threshold5_digit (seed196_block_row block 1 ! 169)"

lemma seed196_exterior_bit_bound: "seed196_exterior_bit block < 2"
  by (simp add: seed196_exterior_bit_def threshold5_digit_def)

lemma seed196_block_physical_action:
  "aperture_four (seed196_152_aperture (seed196_152_row block) 0)
      (seed196_physical_port block) (seed196_exterior_bit block) =
    (seed196_152_aperture (seed196_152_row (Suc block)) 0,
      [seed196_152_sample block 0, seed196_152_sample block 1,
       seed196_152_sample block 2, seed196_152_sample block 3])"
proof -
  let ?w0 = "seed196_block_row block 0"
  let ?w1 = "seed196_block_row block 1"
  let ?w2 = "seed196_block_row block 2"
  let ?w3 = "seed196_block_row block 3"
  let ?w4 = "seed196_block_row block 4"
  have rows: "?w1 = reflected_physical_word 2 ?w0"
    "?w2 = reflected_physical_word 2 ?w1"
    "?w3 = reflected_physical_word 2 ?w2"
    "?w4 = reflected_physical_word 2 ?w3"
    using seed196_block_row_suc[of block 0] seed196_block_row_suc[of block 1]
      seed196_block_row_suc[of block 2] seed196_block_row_suc[of block 3] by (simp_all add: numeral_2_eq_2 numeral_3_eq_3 seed196_four_suc)
  have decimal: "reflected_decimal ?w0" "reflected_decimal ?w1"
    "reflected_decimal ?w2" "reflected_decimal ?w3"
    by (rule seed196_block_row_decimal)+
  have room: "151+18 \<le> length ?w0" "151+18 < length ?w1"
    "151+18 \<le> length ?w2" "151+18 \<le> length ?w3" "151+18 \<le> length ?w4"
    using seed196_block_row_width[of block 0] seed196_block_row_width[of block 1]
      seed196_block_row_width[of block 2] seed196_block_row_width[of block 3]
      seed196_block_row_width[of block 4] by arith+
  have sizes: "length ?w2 = length ?w1" "length ?w4 = Suc (length ?w3)"
    using seed196_block_row_lengths(2,4)[of block] by simp_all
  have parity: "(rev ?w2 ! 150) mod 2 = threshold5_digit (hd (take 18 (drop 151 ?w1)))"
    using seed196_driver_parity_admits[OF decimal(2), of 151] room(2) rows(2) sizes(1)
    by (simp add: hd_drop_conv_nth)
  have successor: "?w4 = seed196_152_row (Suc block)"
    using seed196_152_physical_recurrence[of block] by (simp only: seed196_block_row_def)
  have samples: "hd (take 18 (drop 151 (rev ?w0))) = seed196_152_sample block 0"
    "hd (take 18 (drop 151 ?w1)) = seed196_152_sample block 1"
    "hd (take 18 (drop 151 (rev ?w2))) = seed196_152_sample block 2"
    "hd (take 18 (drop 151 ?w3)) = seed196_152_sample block 3"
    using room by (simp_all add: hd_drop_conv_nth seed196_152_sample_def
      seed196_block_row_def rail_digit_def)
  note composed = aperture_four_physical_compose[OF rows decimal, where base=151 and width=18]
  show ?thesis using composed rows decimal room sizes parity successor samples
    by (simp add: seed196_152_aperture_def seed196_physical_port_def
      seed196_driver_block_inlets seed196_exterior_bit_def seed196_block_row_def)
qed

ML \<open>
 val checked = @{thms seed196_block_port_admitted seed196_exterior_bit_bound seed196_block_physical_action};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted physical block admission";
\<close>
end
