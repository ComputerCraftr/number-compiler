theory Double_Reverse_Rail_Width_Transfer
  imports Double_Reverse_Seed97_Width.Double_Reverse_Seed97_Width
begin

text \<open>Only the two edge triples determine admission to the four-phase
width guard. Different interiors can have the same growth sequence without
sharing the digits at an interior cut.\<close>

lemma rail_width_transfer:
  assumes entry: "(reflected_physical_word 2 ^^ t) seed = w"
    and dec: "reflected_decimal w" and size: "length w = 8"
    and near: "guard_admits w (seed97_width_near 0)"
    and far: "guard_admits (rev w) (seed97_width_far 0)"
  shows "length ((reflected_physical_word 2 ^^ (k+t)) seed) =
    4 + length (seed97_tick (k+3))"
proof -
  have run: "let wt = (reflected_physical_word 2 ^^ k) w; b = k mod 4 in
    reflected_decimal wt \<and> wt \<noteq> [] \<and>
    length wt = length w + (\<Sum>j<k. seed97_width_birth (j mod 4)) \<and>
    guard_admits (if even b = False then rev wt else wt) (seed97_width_near b) \<and>
    guard_admits (if even b = False then wt else rev wt) (seed97_width_far b) \<and>
    rail_digit False 1 wt k = seed97_width_read b"
  proof (rule guard_cycle_sound[where period=4 and cut=1 and complementary=False])
    show "0 < (4::nat)" "even (4::nat)" "0 < (1::nat)" by simp_all
    show "reflected_decimal w" by (rule dec)
    show "w \<noteq> []" using size by auto
    show "guard_admits (if False then rev w else w) (seed97_width_near 0)"
      using near by simp
    show "guard_admits (if False then w else rev w) (seed97_width_far 0)"
      using far by simp
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_ng_sound (seed97_width_near b) (seed97_width_near (Suc b))
      else guard_gr_sound (seed97_width_birth b) (seed97_width_near b) (seed97_width_near (Suc b))"
      using seed97_width_guard_phases(1)[OF b] by simp
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_gr_sound (seed97_width_birth b) (seed97_width_far b) (seed97_width_far (Suc b))
      else guard_ng_sound (seed97_width_far b) (seed97_width_far (Suc b))"
      using seed97_width_guard_phases(2)[OF b] by simp
  next
    show "guard_subset (seed97_width_near 4) (seed97_width_near 0)"
      by (simp add: seed97_width_near_def guard_subset_def)
  next
    show "guard_subset (seed97_width_far 4) (seed97_width_far 0)"
      by (simp add: seed97_width_far_def guard_subset_def)
  next
    fix b :: nat assume b: "b < 4"
    show "guard_reads_digit (seed97_width_near b) (1 - 1) (seed97_width_read b)"
      using seed97_width_guard_phases(3)[OF b] by simp
  qed
  have width: "length ((reflected_physical_word 2 ^^ k) w) =
    8 + (\<Sum>j<k. seed97_width_birth (j mod 4))"
    using run by (simp add: Let_def size)
  have shifted: "(reflected_physical_word 2 ^^ (k+t)) seed =
      (reflected_physical_word 2 ^^ k) w"
    by (subst funpow_add, simp only: comp_apply entry)
  have ref: "length (seed97_tick (k+3)) =
      4 + (\<Sum>j<k. seed97_width_birth (j mod 4))"
    by (subst seed97_tick_after_three, rule seed97_width_guard_run)
  show ?thesis by (subst shifted, subst width, subst ref, arith)
qed

lemma seed12_guard_entry: "(reflected_physical_word 2 ^^ 13) [2,1] = [2,4,7,2,8,7,8,4]"
  by code_simp

lemma seed37_guard_entry: "(reflected_physical_word 2 ^^ 15) [7,3] = [2,4,7,0,2,3,4,4]"
  by code_simp

theorem seed12_width_transfer:
  "length ((reflected_physical_word 2 ^^ (k+13)) [2,1]) = 4 + length (seed97_tick (k+3))"
  by (rule rail_width_transfer[OF seed12_guard_entry];
    simp add: seed97_width_near_def seed97_width_far_def guard_admits_def word_triple_def t_pack_def)

theorem seed37_width_transfer:
  "length ((reflected_physical_word 2 ^^ (k+15)) [7,3]) = 4 + length (seed97_tick (k+3))"
  by (rule rail_width_transfer[OF seed37_guard_entry];
    simp add: seed97_width_near_def seed97_width_far_def guard_admits_def word_triple_def t_pack_def)

ML \<open>
  val checked = @{thms seed12_width_transfer seed37_width_transfer};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail width transfer";
\<close>
end
