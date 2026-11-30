theory Comma_Symbolic_N2_Phase12_Packets
  imports Comma_Symbolic_N2_First_Sector
begin

text \<open>Each source-sector packet binds the actual source exponent, ordered
Entry offset and exact elapsed duration. It does not certify graph liveness.\<close>

lemma comma_symbolic_n2_phase12_sector_1:
  "comma_source_first_sector 1 12 0 70 =
    (21739130435,45,Comma_Next (Comma_Entry 2 0 7))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=1,phase=12,offset=70,headroom=150,near_steps=5,
     terminal=45,period=460,cycle=10,digit=0,residual=148,remainder=43}\<close>)

lemma comma_symbolic_n2_phase12_sector_2:
  "comma_source_first_sector 2 12 0 7 =
    (19230769230,33,Comma_Next (Comma_Entry 3 0 40))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=2,phase=12,offset=7,headroom=33,near_steps=0,
     terminal=33,period=260,cycle=5,digit=7,residual=31,remainder=31}\<close>)

lemma comma_symbolic_n2_phase12_sector_3:
  "comma_source_first_sector 3 12 0 40 =
    (20833333333,21,Comma_Next (Comma_Entry 4 0 73))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=3,phase=12,offset=40,headroom=120,near_steps=3,
     terminal=21,period=480,cycle=10,digit=0,residual=118,remainder=19}\<close>)

lemma comma_symbolic_n2_phase12_sector_4:
  "comma_source_first_sector 4 12 0 73 =
    (18518518517,9,Comma_Next (Comma_Entry 5 0 6))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=4,phase=12,offset=73,headroom=117,near_steps=2,
     terminal=9,period=270,cycle=5,digit=3,residual=115,remainder=7}\<close>)

lemma comma_symbolic_n2_phase12_sector_5:
  "comma_source_first_sector 5 12 0 6 =
    (24999999999,9,Comma_Next (Comma_Entry 6 0 7))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=5,phase=12,offset=6,headroom=74,near_steps=1,
     terminal=9,period=80,cycle=2,digit=6,residual=72,remainder=7}\<close>)

lemma comma_symbolic_n2_phase12_sector_6:
  "comma_source_first_sector 6 12 0 7 =
    (17857142856,37,Comma_Fork 7 0)"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=6,phase=12,offset=7,headroom=113,near_steps=1,
     terminal=37,period=280,cycle=5,digit=7,residual=111,remainder=35}\<close>)

ML \<open>
  val checked = @{thms comma_symbolic_n2_phase12_sector_1 comma_symbolic_n2_phase12_sector_2 comma_symbolic_n2_phase12_sector_3 comma_symbolic_n2_phase12_sector_4 comma_symbolic_n2_phase12_sector_5 comma_symbolic_n2_phase12_sector_6};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 source-sector receipts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 receipts";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 receipt" else ();
\<close>

end
