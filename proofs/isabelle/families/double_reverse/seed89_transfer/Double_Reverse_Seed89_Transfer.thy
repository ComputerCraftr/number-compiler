theory Double_Reverse_Seed89_Transfer
  imports Double_Reverse_Seed196_Onset_Witnesses.Double_Reverse_Seed196_Onset_Witnesses
begin

text \<open>One physical tick maps 89 to 196. The tick offset reverses
which rail reads the units end. No cut index is shifted.\<close>

lemma seed89_entry: "reflected_physical_word 2 [9,8] = [6,9,1]"
  by code_simp

lemma seed89_successor:
  "(reflected_physical_word 2 ^^ Suc t) [9,8] = (reflected_physical_word 2 ^^ t) [6,9,1]"
  by (simp only: funpow_Suc_right comp_apply seed89_entry)

lemma seed89_rail_shift:
  "rail_digit r c ((reflected_physical_word 2 ^^ Suc t) [9,8]) (Suc t) =
    rail_digit (\<not> r) c ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
  by (subst seed89_successor, cases r) (simp_all add: rail_digit_def)

definition seed89_read :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed89_read c t = rail_digit False c ((reflected_physical_word 2 ^^ t) [9,8]) t"

lemma seed89_normalized:
  "seed89_read c (Suc t) = rail_digit True c ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
  unfolding seed89_read_def by (subst seed89_rail_shift) simp

theorem seed89_cut151:
  "seed89_read 151 (3006+k+384) = seed89_read 151 (3006+k)"
proof -
  have shift: "seed89_read 151 (3006+i) =
    rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+i)) [6,9,1]) i" for i
  proof -
    have e: "3006+i = Suc (3005+i)" by arith
    show ?thesis by (subst e, subst seed89_normalized) (simp add: rail_digit_def)
  qed
  show ?thesis by (subst add.assoc, subst shift, subst shift, subst add.assoc[symmetric], rule seed196_cut151_period384)
qed

lemma seed89_stream:
  "seed89_read 152 (3017+k) = seed196_cut152_stream k"
proof -
  have e: "3017+k = Suc (3016+k)" by arith
  show ?thesis by (subst e, subst seed89_normalized) (rule seed196_cut152_stream_def[symmetric])
qed

theorem seed89_cut152:
  "seed89_read 152 (3017+k+768) = seed89_read 152 (3017+k)"
  by (simp only: add.assoc seed89_stream seed196_cut152_stream_period)

theorem seed89_cut152_primitive:
  assumes p: "\<And>k. seed89_read 152 (3017+k+p) = seed89_read 152 (3017+k)" and positive: "0 < p"
  shows "768 \<le> p"
  by (rule seed196_cut152_primitive[OF _ positive]) (simp only: seed89_stream[symmetric] add.assoc[symmetric] p)

theorem seed89_cut152_least_start:
  assumes period: "\<And>t. start \<le> t \<Longrightarrow> seed89_read 152 (t+768) = seed89_read 152 t"
  shows "3017 \<le> start"
proof (rule ccontr)
  assume "\<not>3017 \<le> start"
  then have early: "start \<le> Suc 3015" by arith
  have e: "Suc 3015 + 768 = Suc 3783" by simp
  show False using period[OF early] seed196_cut152_predecessor_pair
    by (simp only: e seed89_normalized; blast)
qed

ML \<open>
 val checked = @{thms seed89_entry seed89_successor seed89_rail_shift seed89_cut151
   seed89_cut152 seed89_cut152_primitive seed89_cut152_least_start};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted predecessor transfer";
\<close>
end
