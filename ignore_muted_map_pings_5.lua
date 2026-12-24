-- Ctrl-click ignore (the stock "Ignore List API" widget) hides that player's
-- chat. As of the 24 Sep 2026 game update it also hides their map pings:
-- api_ignore consumes the draw for the engine, and the ping sound, point
-- tracker, player list, map-mark effects, and chat "added point" line each
-- ask WG.ignoreList.isPlayerIgnored before drawing.
--
-- A ping still arrives in two places. The engine draws the mark, plays the
-- default ping, and flashes the minimap. Separately, every LuaUI widget with
-- a MapDrawCmd hears the same event. One widget returning true only drops
-- the engine half. It does not stop the other widgets.
--
-- This file is the install-folder copy of that behavior. A widget in
-- <datadir>/LuaUI/Widgets/ is not part of the game zip, and the current
-- widget handler does not give those widgets access to widgetHandler, so
-- the older versions cannot wrap the other widgets anymore. The stock
-- widgets already skip ignored players. What is left for this file is the
-- engine half: return true for a point or a line from an ignored player.
--
-- Erases are not consumed. A mark placed before the ignore is already on
-- the map, and an erase from that player is what clears it. The auto eraser
-- relies on the same exception.

local widget = widget ---@type Widget

function widget:GetInfo()
	return {
		name = "Ignore Muted Map Pings",
		desc = "Drops map points and lines from ignored players. Erases still apply.",
		author = "local",
		date = "2026",
		license = "GNU GPL, v2 or later",
		layer = 0,
		enabled = true,
	}
end

-- Prefer the list the stock widget publishes. Fall back to WG.ignoredAccounts
-- (account id, current name, and alias) if that table is the only one present.
-- GetPlayerInfo must be called without false: the 11th return is the options
-- table, and false omits it, so accountid would always be missing.
local function isIgnored(playerID)
	if not playerID then
		return false
	end

	local ignoreList = WG.ignoreList
	if ignoreList and ignoreList.isPlayerIgnored then
		return ignoreList.isPlayerIgnored(playerID)
	end

	local ignored = WG.ignoredAccounts
	if not ignored then
		return false
	end

	local name, _, _, _, _, _, _, _, _, _, playerOpts = Spring.GetPlayerInfo(playerID)
	local accountID = playerOpts and tonumber(playerOpts.accountid) or nil
	if accountID and ignored[accountID] then
		return true
	end
	if name and name ~= "" and ignored[name] then
		return true
	end

	local aliasName = WG.playernames and WG.playernames.getPlayername and WG.playernames.getPlayername(playerID)
	if aliasName and aliasName ~= "" and ignored[aliasName] then
		return true
	end

	return false
end

function widget:MapDrawCmd(playerID, cmdType)
	if cmdType ~= "erase" and isIgnored(playerID) then
		return true
	end
end
