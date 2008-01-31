MACHINE           

	SystemData

SETS

	SIGN = {positive, negative, zero};
	CSTATE = {begin, init_pending, deacc_override, manual};
	SSTATE = {received_update, instruction_issued};
	TSTATE = {received_instruction, new_status};
	DIRECTION = {left, right};
	CSTATUS = {c_on, c_off}

END
