(function () {
  'use strict';

  const DATA = window.IMPA_DATA;
  const META = DATA.meta;
  const LEVELS = DATA.levels;
  const TYPE_ORDER = ['普通', 'Link', 'MoveBlock', 'Color'];
  const TYPE_CLASS = { '普通': 'normal', 'Link': 'link', 'MoveBlock': 'move', 'Color': 'color' };
  const TYPE_SHORT = { '普通': 'N', 'Link': 'L', 'MoveBlock': 'M', 'Color': 'C' };

  const $ = (id) => document.getElementById(id);

  let currentN = 1;
  let step = 0;
  let selectedBlock = null;
  let currentFilter = 'all';
  let searchQuery = '';
  let playing = false;
  let playTimer = null;
  let playSpeed = 700;
  let tileEls = new Map();
  let stateRows = new Map();

  function esc(value) {
    return String(value ?? '').replace(/[&<>"']/g, (ch) => ({
      '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
    }[ch]));
  }

  function typeClass(type) { return TYPE_CLASS[type] || 'normal'; }

  function levelObj(n) { return LEVELS[String(n)]; }

  function typeCountsHtml(level) {
    const counts = level.counts;
    return TYPE_ORDER.filter((t) => counts[t]).map((t) =>
      `<span class="chip type-${typeClass(t)}">${esc(t)} <b>${counts[t]}</b></span>`
    ).join('');
  }

  function targetFor(block, parity) {
    return parity ? block.target1 : block.target0;
  }

  function showToast(message, isError) {
    const el = $('toast');
    el.textContent = message;
    el.classList.toggle('error', !!isError);
    el.classList.add('show');
    window.clearTimeout(showToast._timer);
    showToast._timer = window.setTimeout(() => el.classList.remove('show'), 2200);
  }

  function showCopyFallback(text) {
    const area = $('copyArea');
    area.value = text;
    $('copyModal').hidden = false;
    window.setTimeout(() => {
      area.focus();
      area.select();
    }, 20);
    showToast('请在弹窗中按 Ctrl+C 复制', true);
  }

  async function copyText(text, okMessage) {
    try {
      if (navigator.clipboard && window.isSecureContext) {
        await navigator.clipboard.writeText(text);
      } else {
        throw new Error('clipboard unavailable');
      }
    } catch (_) {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.left = '-9999px';
      document.body.appendChild(ta);
      ta.select();
      let ok = false;
      try { ok = document.execCommand('copy'); } catch (_) { ok = false; }
      document.body.removeChild(ta);
      if (!ok) {
        showCopyFallback(text);
        return;
      }
    }
    const modal = $('copyModal');
    if (modal && !modal.hidden) modal.hidden = true;
    showToast(okMessage || '已复制');
  }

  function renderGlobalStats() {
    const c = META.counts;
    $('globalStats').innerHTML = `
      <div class="stat-cell blue"><div class="stat-num">${c.levels}</div><div class="stat-label">全部关卡</div></div>
      <div class="stat-cell green"><div class="stat-num">${c.solved}</div><div class="stat-label">可解关卡</div></div>
      <div class="stat-cell amber"><div class="stat-num">${c.verified != null ? c.verified : (c.solved - c.optimal)}</div><div class="stat-label">已验证（最短未证）</div></div>
      <div class="stat-cell green"><div class="stat-num">${c.optimal}</div><div class="stat-label">已证最短</div></div>
      <div class="stat-cell"><div class="stat-num">${c.totalSteps}</div><div class="stat-label">解总步数</div></div>
      <div class="stat-cell"><div class="stat-num">${c.totalBlocks}</div><div class="stat-label">方块总数</div></div>
    `;
    $('footerMeta').textContent = `levels.json ${META.hashes['levels.json'].slice(0, 12)}… · solutions.json ${(META.hashes['solutions.json'] || '').slice(0, 12)}… · solver.py ${META.hashes['solver.py'].slice(0, 12)}… · ${META.generated}`;
  }

  function filteredLevels() {
    const q = searchQuery.toLowerCase();
    return Array.from({ length: 80 }, (_, i) => i + 1).filter((n) => {
      const lv = levelObj(n);
      if (currentFilter === 'verified') { if (!(lv.status === 'solved' && !lv.optimal)) return false; }
      else if (currentFilter === 'optimal') { if (!(lv.status === 'solved' && lv.optimal)) return false; }
      else if (currentFilter !== 'all' && lv.status !== currentFilter) return false;
      if (!q) return true;
      return String(n).includes(q) || `lv${n}`.includes(q);
    });
  }

  function renderLevelList() {
    const list = $('levelList');
    const nums = filteredLevels();
    if (!nums.length) {
      list.innerHTML = '<div class="muted" style="grid-column:1/-1;padding:12px 4px;font-size:12px;">没有匹配的关卡</div>';
      return;
    }
    list.innerHTML = nums.map((n) => {
      const lv = levelObj(n);
      let meta;
      if (lv.solution) meta = `${lv.solution.length} 步${lv.optimal ? ' · 已证最短' : ' · 已验证'} · ${lv.N} 块`;
      else if (lv.status === 'impossible') meta = '无解证明';
      else if (lv.status === 'unknown') meta = '未知';
      else meta = `${lv.N} 块`;
      return `<button type="button" class="level-item ${n === currentN ? 'selected' : ''}" data-level="${n}" role="listitem" title="Lv${n} · ${esc(lv.statusLabel)}">
        <span class="level-item-top"><span class="level-num">Lv ${String(n).padStart(2, '0')}</span><span class="level-dot ${lv.status}"></span></span>
        <span class="level-meta">${esc(meta)}${lv.deviceVerified ? '<span class="device-star" title="已真机验证">★</span>' : ''}</span>
      </button>`;
    }).join('');
  }

  function updateListSelection() {
    document.querySelectorAll('.level-item').forEach((el) => {
      const n = Number(el.dataset.level);
      el.classList.toggle('selected', n === currentN);
    });
    const selected = document.querySelector('.level-item.selected');
    if (selected) selected.scrollIntoView({ block: 'nearest' });
  }

  function renderHeader(level) {
    $('levelEyebrow').textContent = `LEVEL ${String(level.n).padStart(2, '0')}`;
    $('levelTitle').textContent = `Lv${level.n}`;
    const badge = $('statusBadge');
    badge.className = `status-badge ${level.status}`;
    badge.textContent = level.statusLabel;
    $('levelSubtitle').textContent = `${level.N} 个方块 · ${level.solution ? `${level.optimal ? '最短解（已证）' : '已验证解'} ${level.solution.length} 步` : level.status === 'impossible' ? '当前模型下任意有限长度无解' : '暂无已验证解'} · 来源 ${level.file}`;
    $('copySeqBtn').disabled = !level.solution;
    const gifLink = $('gifLink');
    if (gifLink) {
      gifLink.href = `gifs/lv${String(level.n).padStart(2, '0')}.gif`;
      gifLink.title = `打开 Lv${level.n} 解题步骤 GIF`;
    }
  }

  function renderSummary(level) {
    const statusClass = level.status === 'solved' ? 'green' : level.status === 'impossible' ? 'red' : 'amber';
    const solutionValue = level.solution ? `${level.solution.length} 步` : level.status === 'impossible' ? '无解' : '—';
    const solutionClass = level.solution ? 'green' : level.status === 'impossible' ? 'red' : 'amber';
    const earlyWin = level.solution && level.solution.winAt && level.solution.winAt !== level.solution.length
      ? ` · 最早第 ${level.solution.winAt} 步通关（末尾 ${level.solution.length - level.solution.winAt} 步冗余）`
      : '';
    const solutionSub = level.solution
      ? `solver.verify ${level.solution.verified ? '✓ 通过' : '✗ 未通过'}${level.solution.allChecked ? ' · 全部 checked' : ''}${level.solution.winAt ? ` · 第 ${level.solution.winAt} 步触发 WIN` : ''}${earlyWin}${level.optimal ? ' · 已证明最短' : ' · 已验证（最短未重证）'}`
      : level.status === 'impossible' ? '旧“无解”结论已撤回' : '暂无结果';
    const device = level.deviceVerified ? '当前解已真机验证' : (level.historicalDeviceVerified ? '历史 55 步真机通过；当前解仅模拟器复验' : (level.solution ? '仅模拟器复验' : '—'));
    $('summaryGrid').innerHTML = `
      <div class="summary-card">
        <div class="k">状态</div>
        <div class="v ${statusClass}">${esc(level.statusLabel)}</div>
        <div class="s">${esc(level.proofSummary)}</div>
      </div>
      <div class="summary-card">
        <div class="k">方块构成</div>
        <div class="v">${level.N} 块</div>
        <div class="type-chips">${typeCountsHtml(level)}</div>
      </div>
      <div class="summary-card">
        <div class="k">解长 / 结论</div>
        <div class="v ${solutionClass}">${esc(solutionValue)}</div>
        <div class="s">${esc(solutionSub)}</div>
      </div>
      <div class="summary-card">
        <div class="k">来源与验证</div>
        <div class="v blue" style="font-size:12px;line-height:1.45;overflow-wrap:anywhere;">${esc(level.file)}</div>
        <div class="s">${esc(device)} · ${level.moves.length} MoveBlock · ${level.linkPairs.length} Link 对</div>
      </div>
    `;
  }

  function buildBoard(level) {
    const board = $('board');
    board.innerHTML = '';
    tileEls = new Map();
    const layout = level.layout;
    board.style.setProperty('--cols', layout.cols);
    board.style.setProperty('--rows', layout.rows);
    board.style.aspectRatio = `${layout.cols} / ${layout.rows}`;
    const posOf = new Map();
    for (const b of level.blocks) {
      const col = Math.round((b.pos[0] - layout.minX) / layout.dx);
      const row = Math.round((layout.maxY - b.pos[1]) / layout.dy);
      posOf.set(b.id, { col, row });
      const tile = document.createElement('div');
      const extra = [
        b.script === 164 ? `is-move toward-${b.toward}` : '',
        b.script === 95 ? 'is-color' : '',
      ].filter(Boolean).join(' ');
      tile.className = `tile state-0 ${extra}`;
      tile.style.gridColumn = String(col + 1);
      tile.style.gridRow = String(row + 1);
      tile.dataset.id = String(b.id);
      tile.dataset.target = String(b.target0);
      tile.dataset.alt = String(b.target1);
      tile.tabIndex = 0;
      tile.setAttribute('role', 'button');
      tile.setAttribute('aria-label', `方块 ${b.id} ${b.type}`);
      tile.innerHTML = `
        <span class="tile-corners" aria-hidden="true"></span>
        <span class="move-arrow" aria-hidden="true"></span>
        <span class="tile-idx">${b.id}</span>
        <span class="tile-state">0</span>
        <span class="tile-glyph" aria-hidden="true"></span>
        <span class="tile-foot"><span class="tile-target">→${b.target0}</span></span>
        <span class="tile-delta"></span>
      `;
      tile.addEventListener('click', () => selectBlock(b.id));
      tile.addEventListener('keydown', (ev) => {
        if (ev.key === 'Enter') { ev.preventDefault(); selectBlock(b.id); }
      });
      board.appendChild(tile);
      tileEls.set(b.id, tile);
    }
    // Link pairs are adjacent and share target colours; merge them visually like the game.
    for (const [a, b] of level.linkPairs) {
      const ta = tileEls.get(a), tb = tileEls.get(b);
      const pa = posOf.get(a), pb = posOf.get(b);
      if (!ta || !tb || !pa || !pb) continue;
      if (pa.col === pb.col && Math.abs(pa.row - pb.row) === 1) {
        const top = pa.row < pb.row ? ta : tb;
        const bottom = pa.row < pb.row ? tb : ta;
        top.classList.add('link-top');
        bottom.classList.add('link-bottom');
      } else if (pa.row === pb.row && Math.abs(pa.col - pb.col) === 1) {
        const left = pa.col < pb.col ? ta : tb;
        const right = pa.col < pb.col ? tb : ta;
        left.classList.add('link-left');
        right.classList.add('link-right');
      }
    }
    $('boardSubtitle').textContent = `${level.N} 个方块 · ${layout.cols}×${layout.rows} 网格 · 底色=目标 / 内部形状=当前状态 · 位置来自 levels.json`;
  }

  function updateBoard(level, state, prevState, parity, stepInfo) {
    const showDelta = $('showDelta').checked;
    const showTargets = $('showTargets').checked;
    $('board').classList.toggle('hide-targets', !showTargets);
    for (const b of level.blocks) {
      const tile = tileEls.get(b.id);
      if (!tile) continue;
      const val = state[b.id];
      const target = targetFor(b, parity);
      const altTarget = targetFor(b, 1 - parity);
      const targetEl = tile.querySelector('.tile-target');
      const stateEl = tile.querySelector('.tile-state');
      const deltaEl = tile.querySelector('.tile-delta');
      stateEl.textContent = String(val);
      tile.dataset.target = String(target);
      tile.dataset.alt = String(altTarget);
      tile.title = `#${b.id} ${b.type} · 状态 ${val} · 目标 ${target}${b.script === 95 ? `（另一 parity 目标 ${altTarget}）` : ''}`;
      tile.setAttribute('aria-label', `方块 ${b.id} ${b.type} 状态 ${val} 目标 ${target}`);
      tile.classList.remove('state-0', 'state-1', 'state-2', 'clicked', 'selected', 'delta-up', 'delta-down', 'show-delta');
      tile.classList.add(`state-${val}`);
      targetEl.textContent = `→${target}`;
      targetEl.className = `tile-target ${val === target ? 'match' : 'mismatch'}`;
      if (stepInfo && stepInfo.j === b.id) tile.classList.add('clicked');
      if (selectedBlock === b.id) tile.classList.add('selected');
      if (showDelta && prevState && step > 0) {
        const diff = val - prevState[b.id];
        if (diff !== 0) {
          tile.classList.add('show-delta', diff > 0 ? 'delta-up' : 'delta-down');
          deltaEl.textContent = diff > 0 ? '▲' : '▼';
          deltaEl.className = `tile-delta ${diff > 0 ? 'up' : 'down'}`;
        } else {
          deltaEl.textContent = '';
          deltaEl.className = 'tile-delta';
        }
      } else {
        deltaEl.textContent = '';
        deltaEl.className = 'tile-delta';
      }
    }
    $('boardEmpty').hidden = !!level.solution;
    if (!level.solution) {
      if (level.status === 'impossible') {
        const thm = `level${level.n}_no_verified_seq`;
        $('boardEmpty').textContent = `Lv${level.n}：已证明在当前精确模型下任意有限长度均无解（Lean 4 定理 ${thm}，详见 CERTIFICATION.md）。`;
      } else {
        $('boardEmpty').textContent = '该关暂无可回放序列。';
      }
    }
  }

  function drawEdges(level, parity, stepInfo) {
    const svg = $('boardEdges');
    const stage = $('boardStage');
    svg.innerHTML = '';
    if (!$('showEdges').checked) return;
    let srcId = null;
    let effectParity = parity;
    if (selectedBlock !== null) {
      srcId = selectedBlock;
      effectParity = parity;
    } else if (stepInfo) {
      srcId = stepInfo.j;
      effectParity = stepInfo.pBefore;
    }
    if (srcId === null || !tileEls.has(srcId)) return;
    const srcTile = tileEls.get(srcId);
    const block = level.blocks[srcId];
    if (!block) return;
    const targets = (effectParity ? block.eff1 : block.eff0) || [];
    const stageRect = stage.getBoundingClientRect();
    if (!stageRect.width || !stageRect.height) return;
    const srcRect = srcTile.getBoundingClientRect();
    const sx = srcRect.left + srcRect.width / 2 - stageRect.left;
    const sy = srcRect.top + srcRect.height / 2 - stageRect.top;
    svg.setAttribute('viewBox', `0 0 ${stageRect.width} ${stageRect.height}`);
    const ns = 'http://www.w3.org/2000/svg';
    const defs = document.createElementNS(ns, 'defs');
    const marker = document.createElementNS(ns, 'marker');
    marker.setAttribute('id', 'edge-arrow');
    marker.setAttribute('viewBox', '0 0 10 10');
    marker.setAttribute('refX', '7');
    marker.setAttribute('refY', '5');
    marker.setAttribute('markerWidth', '7');
    marker.setAttribute('markerHeight', '7');
    marker.setAttribute('orient', 'auto-start-reverse');
    const path = document.createElementNS(ns, 'path');
    path.setAttribute('d', 'M 0 0 L 10 5 L 0 10 z');
    path.setAttribute('fill', '#60a5fa');
    marker.appendChild(path);
    defs.appendChild(marker);
    svg.appendChild(defs);
    for (const tid of targets) {
      if (tid === srcId) continue;
      const tTile = tileEls.get(tid);
      if (!tTile) continue;
      const tr = tTile.getBoundingClientRect();
      const tx = tr.left + tr.width / 2 - stageRect.left;
      const ty = tr.top + tr.height / 2 - stageRect.top;
      const line = document.createElementNS(ns, 'line');
      line.setAttribute('x1', sx.toFixed(1));
      line.setAttribute('y1', sy.toFixed(1));
      line.setAttribute('x2', tx.toFixed(1));
      line.setAttribute('y2', ty.toFixed(1));
      line.setAttribute('stroke', 'rgba(96, 165, 250, .68)');
      line.setAttribute('stroke-width', '1.8');
      line.setAttribute('stroke-dasharray', '5 4');
      line.setAttribute('marker-end', 'url(#edge-arrow)');
      svg.appendChild(line);
    }
  }

  function buildTimeline(level) {
    const timeline = $('timeline');
    timeline.innerHTML = '';
    if (!level.solution) {
      timeline.innerHTML = '<div class="timeline-empty">无可回放的点击序列。</div>';
      $('timelineInfo').textContent = level.status === 'impossible' ? '无解证明：任意有限长度不可达' : '—';
      return;
    }
    $('timelineInfo').textContent = `共 ${level.solution.length} 步${level.solution.winAt && level.solution.winAt !== level.solution.length ? `（第 ${level.solution.winAt} 步首次 WIN）` : ''} · 点击方块编号（0-based）`;
    level.solution.seq.forEach((j, idx) => {
      const b = level.blocks[j];
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'step-chip';
      btn.dataset.step = String(idx + 1);
      btn.innerHTML = `<span class="step-n">${idx + 1}</span><span class="step-j type-${typeClass(b.type)}">#${j}</span>`;
      btn.title = `第 ${idx + 1} 步：点击方块 ${j}（${b.type}）`;
      btn.addEventListener('click', () => setStep(idx + 1));
      timeline.appendChild(btn);
    });
  }

  function updateTimelineActive() {
    document.querySelectorAll('.step-chip').forEach((chip) => {
      const active = Number(chip.dataset.step) === step;
      chip.classList.toggle('active', active);
      if (active) chip.scrollIntoView({ block: 'nearest', inline: 'nearest' });
    });
  }

  function buildStateTable(level) {
    const body = $('stateTableBody');
    body.innerHTML = '';
    stateRows = new Map();
    for (const b of level.blocks) {
      const tr = document.createElement('tr');
      tr.dataset.id = String(b.id);
      tr.innerHTML = `
        <td>${b.id}</td>
        <td class="type-cell t-${typeClass(b.type)}">${esc(b.type)}</td>
        <td class="st-${b.init}">${b.init}</td>
        <td class="cur-cell st-0">0</td>
        <td class="tgt-cell">0</td>
        <td class="match-cell">—</td>
      `;
      tr.addEventListener('click', () => selectBlock(b.id));
      body.appendChild(tr);
      stateRows.set(b.id, tr);
    }
  }

  function updateStateTable(level, state, parity, stepInfo) {
    let matched = 0;
    for (const b of level.blocks) {
      const tr = stateRows.get(b.id);
      if (!tr) continue;
      const val = state[b.id];
      const target = targetFor(b, parity);
      const ok = val === target;
      if (ok) matched += 1;
      const curCell = tr.querySelector('.cur-cell');
      curCell.textContent = String(val);
      curCell.className = `cur-cell st-${val}`;
      const tgtCell = tr.querySelector('.tgt-cell');
      tgtCell.textContent = b.target0 === b.target1 ? String(b.target0) : `${b.target0}/${b.target1}`;
      const matchCell = tr.querySelector('.match-cell');
      matchCell.textContent = ok ? '✓' : `✗ ${val}→${target}`;
      matchCell.className = `match-cell ${ok ? 'ok' : 'bad'}`;
      tr.classList.toggle('clicked-row', !!(stepInfo && stepInfo.j === b.id));
      tr.classList.toggle('selected-row', selectedBlock === b.id);
    }
    $('stateMatch').textContent = `匹配 ${matched} / ${level.N}${matched === level.N ? ' · 目标命中' : ''}`;
  }

  function renderCurrentStep(level, state, parity, stepInfo) {
    const T = level.solution ? level.solution.length : 0;
    $('stepBadge').textContent = level.solution ? `STEP ${step} / ${T}` : '—';
    const box = $('currentStepBox');
    if (!level.solution) {
      box.innerHTML = `<div class="step-empty">${esc(level.proofSummary)}</div>`;
      return;
    }
    if (step === 0) {
      const mism = level.blocks.filter((b) => state[b.id] !== targetFor(b, 0)).length;
      box.innerHTML = `
        <div class="step-summary"><span class="step-click-big">初始状态</span><span class="mini-badge">parity ${parity}</span></div>
        <dl class="step-kv">
          <dt>方块数</dt><dd>${level.N}</dd>
          <dt>当前差异</dt><dd>${mism} 块未匹配目标</dd>
          <dt>下一步</dt><dd>${level.solution.length ? `点击方块 #${level.solution.seq[0]}` : '—'}</dd>
        </dl>`;
      return;
    }
    const info = level.solution.steps[step - 1];
    const b = level.blocks[info.j];
    const prev = level.solution.states[step - 1];
    const cur = level.solution.states[step];
    const changes = level.blocks.map((bb) => ({
      id: bb.id, type: bb.type, before: prev[bb.id], after: cur[bb.id], diff: cur[bb.id] - prev[bb.id],
    })).filter((x) => x.diff !== 0);
    const changeHtml = changes.map((c) =>
      `<span class="step-mini ${c.diff > 0 ? 'up' : 'down'}">#${c.id} ${c.before}→${c.after} ${c.diff > 0 ? '▲' : '▼'}</span>`
    ).join('');
    const boostTargets = (info.pBefore ? b.eff1 : b.eff0) || [];
    box.innerHTML = `
      <div class="step-summary">
        <span class="step-click-big">#${info.j}</span>
        <span class="chip type-${typeClass(b.type)}">${esc(b.type)}</span>
        ${info.win ? '<span class="mini-badge win">WIN</span>' : ''}
      </div>
      <dl class="step-kv">
        <dt>动作</dt><dd>点击方块 #${info.j}（${esc(b.type)}）</dd>
        <dt>parity</dt><dd>${info.pBefore} → ${info.pAfter}</dd>
        <dt>checked</dt><dd>${info.checked ? 'true（有效点击）' : 'false'}</dd>
        <dt>win</dt><dd>${info.win ? 'true' : 'false'}</dd>
        <dt>状态变化</dt><dd>${changes.length ? changes.length + ' 个方块' : '无状态变化'}</dd>
        <dt>静态 boost 参照</dt><dd>${boostTargets.length ? boostTargets.map((x) => '#' + x).join(' ') : '无'}</dd>
      </dl>
      ${changeHtml ? `<div class="step-list">${changeHtml}</div>` : ''}
    `;
  }

  function renderBlockDetail(level, state, parity, stepInfo) {
    let id = selectedBlock;
    if (id === null && stepInfo) id = stepInfo.j;
    if (id === null) id = 0;
    const b = level.blocks[id];
    if (!b) return;
    const val = state[b.id];
    const target = targetFor(b, parity);
    $('blockDetailSub').textContent = selectedBlock !== null ? `已选中 #${id}` : (stepInfo ? `当前点击 #${id}` : `默认 #${id}`);
    const typeChip = `<span class="chip type-${typeClass(b.type)}">${esc(b.type)}</span>`;
    const linkText = b.link !== null && b.link !== undefined ? ` ↔ #${b.link}` : '无';
    const eff0 = b.eff0.length ? b.eff0.map((x) => '#' + x).join(' ') : '无';
    const eff1 = b.eff1.length ? b.eff1.map((x) => '#' + x).join(' ') : '无';
    const rawLists = [];
    if (b.blocklist.length) rawLists.push(`blocklist: ${b.blocklist.map((x) => '#' + x).join(' ')}`);
    if (b.targetlist.length) rawLists.push(`targetlist: ${b.targetlist.map((x) => '#' + x).join(' ')}`);
    $('blockDetail').innerHTML = `
      <div class="detail-top">
        <span class="detail-id">#${b.id}</span>
        ${typeChip}
        <span class="mini-badge">当前 ${val} / 目标 ${target}</span>
        ${b.paritySensitive ? '<span class="mini-badge">parity 敏感</span>' : ''}
      </div>
      <dl class="detail-grid">
        <dt>状态</dt><dd>初 ${b.init} · 当前 ${val} · 目标 ${b.target0}${b.target0 !== b.target1 ? ' / ' + b.target1 : ''}</dd>
        <dt>位置</dt><dd>x=${b.pos[0]}, y=${b.pos[1]}</dd>
        <dt>标识</dt><dd>go=${b.go} · go_name=${b.goName || '—'} · mb=${b.mb}</dd>
        <dt>Link 对端</dt><dd>${linkText}</dd>
        <dt>boost 目标</dt><dd>p0: ${eff0}<br>p1: ${eff1}</dd>
        <dt>原始列表</dt><dd>${rawLists.length ? rawLists.join('<br>') : '—'}</dd>
      </dl>
      <p class="detail-note" style="margin-top:6px;">boost 目标为静态参照；Link 分支与 MoveBlock 列表实际由点击时状态和 parity 决定。当前步骤的精确变化见「当前步骤」。</p>
    `;
  }

  function updatePlaybackControls(level) {
    const sol = level.solution;
    const T = sol ? sol.length : 0;
    $('stepSlider').max = String(T);
    $('stepSlider').value = String(step);
    $('stepReadout').textContent = sol ? `${step} / ${T}` : '—';
    const parity = sol ? sol.parities[step] : 0;
    $('parityBadge').textContent = `parity ${parity}`;
    const info = sol && step > 0 ? sol.steps[step - 1] : null;
    $('winBadge').hidden = !(info && info.win);
    const disabled = !sol;
    $('firstBtn').disabled = disabled || step === 0;
    $('prevBtn').disabled = disabled || step === 0;
    $('nextBtn').disabled = disabled || step >= T;
    $('lastBtn').disabled = disabled || step >= T;
    $('playBtn').disabled = disabled;
    $('playBtn').textContent = playing ? '⏸' : '▶';
    $('stepSlider').disabled = disabled;
  }

  function renderReport(level) {
    const c = META.counts;
    const proofLines = level.status === 'impossible'
      ? [
          '旧版“无解”结论已撤回：MoveBlock 在奇 parity 被点击时，旧求解器错误使用了 S0 列表而不是 S1 列表。',
          '旧的无界无解证明（空间投影 / Lean 证书 / 事件顺序必要条件）均建立在错误的状态转移上，已作废；详见 CORRECTION_2026-12-18.md。',
        ]
      : level.status === 'unknown'
        ? [
            '当前没有已验证点击序列。',
            '详见 README / CORRECTION_2026-12-18.md。',
          ]
        : [
            `点击序列长度 ${level.solution.length}；逐步模拟状态、parity、checked、win 全部可在左侧回放查看。`,
            ...(level.solution.winAt && level.solution.winAt !== level.solution.length
              ? [`注意：第 ${level.solution.winAt} 步已首次触发 win；保存序列末尾 ${level.solution.length - level.solution.winAt} 步为冗余尾缀。`]
              : []),
            `solver.verify 复验：${level.solution.verified ? '通过（全部点击 checked=true）' : '未通过'}`,
            level.optimal ? '最短性：已证明不存在更短合法序列（SAT 不可行或等价精确证明；见 CERTIFICATION.md）。' : '最短性：修正后的 MoveBlock 规则下尚未重新证明最短（仅逐步验证通过；旧模型下的最短性证明已撤回）。',
            level.deviceVerified
              ? '真机复验：是（当前保存序列已真机通关）'
              : (level.deviceNote ? `真机复验：${level.deviceNote}` : '真机复验：尚未单独记录（仅精确模拟器复验）'),
            level.n === 61 ? 'Lv61 补充：旧 55 步序列含可删循环，非最短；T=1..18 已全部 INFEASIBLE。' : '',
            `全库复验入口：python tools/verify_all.py（${c.solved}/${c.levels} 全部通过；总步数 ${c.totalSteps}；${c.optimal} 关已证最短，${c.solved - c.optimal} 关为已验证解）。`,
          ];
    const seqText = level.solution ? JSON.stringify(level.solution.seq) : '（无已验证解）';
    $('reportBox').innerHTML = `
      <div class="report-callout ${level.status}">
        <h4>${esc(level.statusLabel)}</h4>
        <p>${esc(level.proofSummary)}</p>
      </div>
      <div class="report-grid">
        <div class="kv-block">
          <h4>关键信息</h4>
          <ul>
            <li>关卡：Lv${level.n} · ${level.N} 个方块 · ${esc(typeText(level))}</li>
            <li>来源文件：<code>${esc(level.file)}</code></li>
            <li>MoveBlock：${level.moves.length} 个${level.moves.length ? `（${level.moves.map((x) => '#' + x).join(' ')}）` : ''}；Link 对：${level.linkPairs.length ? level.linkPairs.map((p) => `#${p[0]}↔#${p[1]}`).join(' ') : '无'}</li>
            <li>初始：<code>${level.initString}</code></li>
            <li>目标：<code>${level.target0String}</code>${level.parityTargetDependent ? ` / <code>${level.target1String}</code>` : ''}</li>
            <li>状态统计：可解 ${c.solved} / 已证最短 ${c.optimal} / 已验证（最短未证）${c.verified != null ? c.verified : (c.solved - c.optimal)} / 无解 ${c.impossible} / 未知 ${c.unknown}（共 ${c.levels} 关）</li>
          </ul>
        </div>
        <div class="kv-block">
          <h4>${level.status === 'solved' ? '点击序列与验证' : '证明 / 搜索记录'}</h4>
          ${level.solution ? `<code class="seq-code">[${level.solution.seq.join(', ')}]</code>` : ''}
          <ul style="margin-top:8px;">${proofLines.filter(Boolean).map((x) => `<li>${esc(x)}</li>`).join('')}</ul>
        </div>
      </div>
    `;
  }

  function typeText(level) {
    return TYPE_ORDER.filter((t) => level.counts[t]).map((t) => `${t} ${level.counts[t]}`).join(' · ');
  }

  function makeMarkdown(level) {
    const lines = [];
    lines.push(`## Lv${level.n} — ${level.statusLabel}`);
    lines.push('');
    lines.push(`- 方块数：${level.N}（${typeText(level)}）`);
    lines.push(`- 来源文件：\`${level.file}\``);
    lines.push(`- 状态：${level.statusLabel}`);
    lines.push(`- 结论：${level.proofSummary}`);
    if (level.solution) {
      lines.push(`- 解长：${level.solution.length} 步${level.optimal ? '（已证明最短）' : ''}${level.solution.winAt && level.solution.winAt !== level.solution.length ? `（第 ${level.solution.winAt} 步已首次 WIN；末尾 ${level.solution.length - level.solution.winAt} 步为冗余尾缀）` : ''}`);
      lines.push(`- 点击序列（0-based，\`solver.apply\` 参数顺序）：\`[${level.solution.seq.join(', ')}]\``);
      lines.push(`- 模拟器复验：\`solver.verify\` ${level.solution.verified ? '通过' : '未通过'}${level.solution.allChecked ? '（全部点击 checked=true）' : ''}${level.solution.winAt ? `（第 ${level.solution.winAt} 步 win）` : ''}`);
      lines.push(`- 最短性：${level.optimal ? '已证明不存在更短合法序列（见 CERTIFICATION.md）' : '尚未在修正后的 MoveBlock 规则下重新证明（仅逐步验证通过）'}`);
      lines.push(`- 真机复验：${level.deviceVerified ? '是（当前保存序列已真机通关）' : (level.deviceNote ? `否（${level.deviceNote}）` : '未单独记录（仅模拟器复验）')}`);
    } else if (level.status === 'impossible') {
      lines.push('- 旧版“无解”结论已撤回（MoveBlock 奇 parity 自身 boost 列表的建模 bug，见 `CORRECTION_2026-12-18.md`）。');
    }
    lines.push(`- 输入哈希：\`levels.json\` \`${META.hashes['levels.json']}\`；\`solver.py\` \`${META.hashes['solver.py']}\``);
    return lines.join('\n');
  }

  function makeProofText(level) {
    if (level.status === 'impossible') {
      return `Lv${level.n}：旧版“无解”结论已撤回（MoveBlock 奇 parity 自身 boost 列表的建模 bug，见 CORRECTION_2026-12-18.md）。`;
    }
    if (level.solution) {
      const base = `Lv${level.n}：${level.optimal ? '最短解（已证）' : '已验证解'}，长度 ${level.solution.length} 步；solver.verify 通过（全部点击 checked=true、首次 WIN 在最后一步）`;
      const opt = level.optimal ? '；已证明不存在更短合法序列（见 CERTIFICATION.md）' : '；修正后的 MoveBlock 规则下尚未重新证明最短（仅逐步验证通过，见 CORRECTION_2026-12-18.md）';
      return base + opt + `${level.n === 61 ? '；Lv61 旧 55 步序列含可删循环，T=1..18 已 INFEASIBLE' : ''}${level.deviceVerified ? '；当前解已真机验证' : (level.deviceNote ? `；${level.deviceNote}` : '')}。`;
    }
    return `Lv${level.n}：暂无结果。`;
  }

  function renderLevel(n, opts = {}) {
    if (!Number.isInteger(n) || n < 1 || n > 80) n = 1;
    pausePlayback();
    currentN = n;
    step = 0;
    selectedBlock = null;
    const level = levelObj(n);
    $('searchInput').value = $('searchInput').value; // no-op, preserve filter
    if (!opts.fromHash) {
      try { history.replaceState(null, '', `#level=${n}`); } catch (_) {}
    }
    renderHeader(level);
    renderSummary(level);
    buildBoard(level);
    buildTimeline(level);
    buildStateTable(level);
    renderReport(level);
    updateListSelection();
    renderStep();
    drawEdges(level, 0, null);
  }

  function renderStep() {
    const level = levelObj(currentN);
    const sol = level.solution;
    const T = sol ? sol.length : 0;
    if (step < 0) step = 0;
    if (step > T) step = T;
    const state = sol ? sol.states[step] : level.blocks.map((b) => b.init);
    const parity = sol ? sol.parities[step] : 0;
    const prevState = sol && step > 0 ? sol.states[step - 1] : null;
    const stepInfo = sol && step > 0 ? sol.steps[step - 1] : null;
    updateBoard(level, state, prevState, parity, stepInfo);
    updatePlaybackControls(level);
    renderCurrentStep(level, state, parity, stepInfo);
    updateStateTable(level, state, parity, stepInfo);
    renderBlockDetail(level, state, parity, stepInfo);
    updateTimelineActive();
    drawEdges(level, parity, stepInfo);
    if (playing && step >= T) pausePlayback();
  }

  function setStep(newStep) {
    const level = levelObj(currentN);
    const T = level.solution ? level.solution.length : 0;
    newStep = Math.max(0, Math.min(T, newStep));
    if (newStep === step) return;
    step = newStep;
    selectedBlock = null;
    renderStep();
  }

  function selectBlock(id) {
    selectedBlock = id;
    const level = levelObj(currentN);
    const sol = level.solution;
    const state = sol ? sol.states[step] : level.blocks.map((b) => b.init);
    const parity = sol ? sol.parities[step] : 0;
    const stepInfo = sol && step > 0 ? sol.steps[step - 1] : null;
    updateBoard(level, state, sol && step > 0 ? sol.states[step - 1] : null, parity, stepInfo);
    renderBlockDetail(level, state, parity, stepInfo);
    updateStateTable(level, state, parity, stepInfo);
    drawEdges(level, parity, stepInfo);
  }

  function pausePlayback() {
    playing = false;
    if (playTimer) { window.clearInterval(playTimer); playTimer = null; }
    const btn = $('playBtn');
    if (btn) btn.textContent = '▶';
  }

  function togglePlayback() {
    const level = levelObj(currentN);
    if (!level.solution) return;
    if (playing) { pausePlayback(); return; }
    if (step >= level.solution.length) setStep(0);
    playing = true;
    $('playBtn').textContent = '⏸';
    playTimer = window.setInterval(() => {
      const lv = levelObj(currentN);
      if (!playing || step >= lv.solution.length) { pausePlayback(); return; }
      setStep(step + 1);
      if (step >= lv.solution.length) pausePlayback();
    }, playSpeed);
  }

  function restartPlayTimer() {
    if (!playing) return;
    window.clearInterval(playTimer);
    playTimer = window.setInterval(() => {
      const lv = levelObj(currentN);
      if (!playing || step >= lv.solution.length) { pausePlayback(); return; }
      setStep(step + 1);
      if (step >= lv.solution.length) pausePlayback();
    }, playSpeed);
  }

  function downloadJson() {
    const level = levelObj(currentN);
    const compact = {
      n: level.n,
      file: level.file,
      status: level.status,
      statusLabel: level.statusLabel,
      proofSummary: level.proofSummary,
      N: level.N,
      counts: level.counts,
      deviceVerified: level.deviceVerified,
      historicalDeviceVerified: level.historicalDeviceVerified,
      deviceNote: level.deviceNote,
      solution: level.solution ? { seq: level.solution.seq, length: level.solution.length, verified: level.solution.verified, winAt: level.solution.winAt } : null,
      blocks: level.blocks.map((b) => ({ id: b.id, type: b.type, init: b.init, target0: b.target0, target1: b.target1, pos: b.pos, link: b.link })),
      hashes: META.hashes,
    };
    const blob = new Blob([JSON.stringify(compact, null, 2)], { type: 'application/json;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `impa-lv${level.n}.json`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    window.setTimeout(() => URL.revokeObjectURL(url), 1000);
    showToast(`已下载 impa-lv${level.n}.json`);
  }

  function buildOverview() {
    const body = $('overviewBody');
    const rows = [];
    for (let n = 1; n <= 80; n++) {
      const lv = levelObj(n);
      const types = TYPE_ORDER.filter((t) => lv.counts[t]).map((t) => `${t} ${lv.counts[t]}`).join(' · ');
      let result;
      if (lv.solution) result = `${lv.solution.length} 步${lv.optimal ? '（最短）' : '（已验证）'}${lv.solution.verified ? ' ✓' : ' ✗'}${lv.solution.winAt && lv.solution.winAt !== lv.solution.length ? `（${lv.solution.winAt} 步通关）` : ''}`;
      else if (lv.status === 'impossible') result = '旧“无解”已撤回';
      else result = '—';
      rows.push(`<tr data-level="${n}">
        <td><b>Lv${n}</b></td>
        <td class="ov-status ${lv.status}">${esc(lv.statusLabel)}</td>
        <td>${lv.N}</td>
        <td>${esc(types)}</td>
        <td>${esc(result)}</td>
        <td>${lv.deviceVerified ? '★' : (lv.historicalDeviceVerified ? '旧55非最短' : '—')}</td>
        <td><span class="ellipsis" title="${esc(lv.file)}">${esc(lv.file)}</span></td>
      </tr>`);
    }
    body.innerHTML = rows.join('');
    body.querySelectorAll('tr').forEach((tr) => {
      tr.addEventListener('click', () => {
        closeModal('overviewModal');
        renderLevel(Number(tr.dataset.level));
      });
    });
  }

  function overviewMarkdown() {
    const lines = [
      '| 关卡 | 状态 | 方块数 | 类型构成 | 解长 / 结论 | 真机 | 文件 |',
      '|---|---|---:|---|---|---|---|',
    ];
    for (let n = 1; n <= 80; n++) {
      const lv = levelObj(n);
      const types = TYPE_ORDER.filter((t) => lv.counts[t]).map((t) => `${t} ${lv.counts[t]}`).join(' · ');
      let result;
      if (lv.solution) result = `${lv.solution.length} 步${lv.optimal ? '（最短）' : ''}${lv.solution.verified ? ' ✓' : ' ✗'}${lv.solution.winAt && lv.solution.winAt !== lv.solution.length ? `（${lv.solution.winAt} 步通关）` : ''}`;
      else if (lv.status === 'impossible') result = '无解（Lean 证明）';
      else result = '—';
      lines.push(`| Lv${n} | ${lv.statusLabel} | ${lv.N} | ${types} | ${result} | ${lv.deviceVerified ? '是' : (lv.historicalDeviceVerified ? '历史55步（非最短）' : '—')} | \`${lv.file}\` |`);
    }
    return lines.join('\n');
  }

  function renderLegend() {
    $('legendBody').innerHTML = `
      <h4>游戏原生视觉规则（已与真机截图核对）</h4>
      <p><b>底色 = 目标状态</b>（与当前 parity 一致）：</p>
      <div class="legend-swatches">
        <span class="legend-swatch"><span class="legend-dot" style="background:#6f4458;"></span>目标 0 → 紫红底 + 粉色形状</span>
        <span class="legend-swatch"><span class="legend-dot" style="background:#705d3e;"></span>目标 1 → 棕色底 + 黄色形状</span>
        <span class="legend-swatch"><span class="legend-dot" style="background:#33476a;"></span>目标 2 → 深蓝底 + 亮蓝形状</span>
      </div>
      <p><b>中间形状大小 = 当前状态</b>：</p>
      <div class="legend-swatches">
        <span class="legend-swatch"><span class="legend-dot" style="width:6px;height:6px;background:#feca57;border-radius:20%;"></span>状态 0：小点（约 12%）</span>
        <span class="legend-swatch"><span class="legend-dot" style="width:17px;height:17px;background:#feca57;border-radius:20%;"></span>状态 1：中块（约 43%）</span>
        <span class="legend-swatch"><span class="legend-dot" style="width:30px;height:30px;background:#feca57;border-radius:19%;"></span>状态 2：大块（约 86%，近乎填满）</span>
      </div>
      <p>方块左上角是 0-based <b>编号</b>，右上角是 <b>当前状态数字</b>；右下角 <code>→n</code> 是当前 parity 的目标数字（默认隐藏，可在棋盘右上角开启“目标数字”）。</p>
      <h4>特殊方块</h4>
      <ul>
        <li><b>ColorBlock（script 95）</b>：四角有彩色直角括号，括号颜色是<b>另一个 parity</b> 的目标颜色；切换 parity 时底色/括号会交换（来自 <code>target</code> / <code>tostatu</code>）。</li>
        <li><b>MoveBlock（script 164）</b>：方块外侧带三角箭头，方向来自 <code>toward</code>：0 左、1 右、2 上、3 下；颜色随当前目标色。</li>
        <li><b>LinkBlock（script 132）</b>：相邻两端在棋盘上合并为一个长圆角块（与游戏一致）。</li>
        <li><b>普通方块（script 168）</b>：无额外标记，只显示原生底色与内部形状。</li>
      </ul>
      <p>棋盘位置来自每关 <code>pos</code>；方块编号与 <code>solver.apply</code>、<code>solutions.json</code> 完全一致。</p>
      <h4>回放辅助覆盖层</h4>
      <p>选中/点击的方块有白色高亮环；状态变化时出现 ▲/▼（绿色升 / 红色降）与脉冲动画（可在右上角关闭“变化箭头”）。蓝色虚线箭头是当前点击/选中方块的静态 boost 目标参照。</p>
      <h4>回放与连线</h4>
      <ul>
        <li>点击棋盘/序列 chip/滑块切换步骤；空格播放暂停，←/→ 上下一步，Home/End 初始/终局。</li>
        <li>蓝色虚线箭头表示「当前点击方块在当前 parity 下的静态 boost 目标」（Link 同时包含两端的分支效果；实际触发由状态决定）。</li>
        <li>Link 方块在棋盘上标为 L；ShowBlockList/TargetList 详见方块详情。</li>
      </ul>
      <h4>状态含义（严格区分）</h4>
      <ul>
        <li><b style="color:var(--green)">最短解（已证）</b>：74 关。<code>solutions.json</code> 点击序列均通过 <code>solver.verify</code> 逐点击复验（全部 checked=true、首次 WIN 在最后一步、终点命中目标），且在修正后的模型下已证明不存在更短合法序列（见 <code>CERTIFICATION.md</code>）。★ 表示当前保存序列另有真机复验记录（Lv1/53/64/71）。Lv61 历史真机验证的是旧 55 步合法序列（含可删循环）；现保存 19 步最短解。</li>
        <li><b style="color:var(--amber)">已验证解</b>：Lv72、Lv73、Lv74、Lv76、Lv77、Lv79 共 6 关。点击序列逐步验证通过，但这些关卡含 MoveBlock；旧模型下的最短性证明不适用于修正后的规则，暂未重新证明最短（H−1 精确检验为 UNKNOWN/超时，不代表无解）。</li>
        <li><b style="color:var(--red)">旧“无解”结论已撤回</b>：此前 Lv72、Lv73 的“无解”证明（空间投影 / Lean 4 证书 / 事件顺序必要条件）系 <code>solver.py</code> 的 MoveBlock 规则 bug——奇 parity 点击 MoveBlock 自己时错误使用了 S0 而非 S1。B 站视频 BV1164y1v75U 的 P9/P10 实际解出了这两关；修正后 Lv72 为 17 步、Lv73 为 23 步（均已逐步验证）。详见 <code>CORRECTION_2026-12-18.md</code>。</li>
        <li><b>未知</b>：无（unknown=0）。</li>
      </ul>
      <h4>复现入口</h4>
      <p><code>python tools/verify_all.py</code>（80/80 通过）· <code>python tools/make_gifs.py --out gifs</code> · 修正说明 <code>CORRECTION_2026-12-18.md</code> · 数据 <code>data/levels.json</code> + <code>data/solutions.json</code> + <code>data/optimal_progress.json</code></p>
    `;
  }

  function openModal(id) {
    const modal = $(id);
    modal.hidden = false;
    const close = modal.querySelector('.modal-close');
    if (close) close.focus();
  }

  function closeModal(id) {
    $(id).hidden = true;
  }

  function readHashLevel() {
    const m = window.location.hash.match(/(?:level=)?(\d+)/);
    if (!m) return null;
    const n = Number(m[1]);
    return n >= 1 && n <= 80 ? n : null;
  }

  function bindEvents() {
    $('searchInput').addEventListener('input', (ev) => {
      searchQuery = ev.target.value.trim();
      renderLevelList();
    });
    $('filterTabs').addEventListener('click', (ev) => {
      const btn = ev.target.closest('.filter-tab');
      if (!btn) return;
      currentFilter = btn.dataset.filter;
      document.querySelectorAll('.filter-tab').forEach((x) => x.classList.toggle('active', x === btn));
      renderLevelList();
    });
    $('levelList').addEventListener('click', (ev) => {
      const item = ev.target.closest('.level-item');
      if (!item) return;
      renderLevel(Number(item.dataset.level));
    });

    $('firstBtn').addEventListener('click', () => setStep(0));
    $('prevBtn').addEventListener('click', () => setStep(step - 1));
    $('nextBtn').addEventListener('click', () => setStep(step + 1));
    $('lastBtn').addEventListener('click', () => { const lv = levelObj(currentN); setStep(lv.solution ? lv.solution.length : 0); });
    $('playBtn').addEventListener('click', togglePlayback);
    $('stepSlider').addEventListener('input', (ev) => setStep(Number(ev.target.value)));
    $('speedSelect').addEventListener('change', (ev) => {
      playSpeed = Number(ev.target.value);
      restartPlayTimer();
    });
    $('showEdges').addEventListener('change', () => {
      const level = levelObj(currentN);
      const sol = level.solution;
      drawEdges(level, sol ? sol.parities[step] : 0, sol && step > 0 ? sol.steps[step - 1] : null);
    });
    $('showTargets').addEventListener('change', () => renderStep());
    $('showDelta').addEventListener('change', () => renderStep());

    $('copyMarkdownBtn').addEventListener('click', () => copyText(makeMarkdown(levelObj(currentN)), `已复制 Lv${currentN} Markdown`));
    $('copyProofBtn').addEventListener('click', () => copyText(makeProofText(levelObj(currentN)), '已复制证明摘要'));
    $('copyReportBlockBtn').addEventListener('click', () => copyText(makeMarkdown(levelObj(currentN)), '已复制本关报告块'));
    $('copySeqBtn').addEventListener('click', () => {
      const level = levelObj(currentN);
      if (!level.solution) { showToast('本关没有已验证点击序列', true); return; }
      copyText(JSON.stringify(level.solution.seq), `已复制 Lv${currentN} 点击序列`);
    });
    $('downloadJsonBtn').addEventListener('click', downloadJson);
    $('printBtn').addEventListener('click', () => window.print());

    $('openOverviewBtn').addEventListener('click', () => { buildOverview(); openModal('overviewModal'); });
    $('openLegendBtn').addEventListener('click', () => { renderLegend(); openModal('legendModal'); });
    $('copyOverviewBtn').addEventListener('click', () => copyText(overviewMarkdown(), '已复制 80 关 Markdown 总表'));
    document.querySelectorAll('.modal-backdrop').forEach((backdrop) => {
      backdrop.addEventListener('mousedown', (ev) => { if (ev.target === backdrop) backdrop.hidden = true; });
    });
    document.querySelectorAll('.modal-close').forEach((btn) => {
      btn.addEventListener('click', () => closeModal(btn.dataset.close));
    });

    document.addEventListener('keydown', (ev) => {
      if (ev.key === 'Escape') {
        document.querySelectorAll('.modal-backdrop:not([hidden])').forEach((m) => { m.hidden = true; });
        return;
      }
      const tag = (ev.target && ev.target.tagName) || '';
      if (['INPUT', 'SELECT', 'TEXTAREA', 'BUTTON'].includes(tag)) return;
      if (document.querySelector('.modal-backdrop:not([hidden])')) return;
      if (ev.key === 'ArrowLeft') { ev.preventDefault(); pausePlayback(); setStep(step - 1); }
      else if (ev.key === 'ArrowRight') { ev.preventDefault(); pausePlayback(); setStep(step + 1); }
      else if (ev.key === 'Home') { ev.preventDefault(); pausePlayback(); setStep(0); }
      else if (ev.key === 'End') { ev.preventDefault(); pausePlayback(); const lv = levelObj(currentN); setStep(lv.solution ? lv.solution.length : 0); }
      else if (ev.key === ' ') { ev.preventDefault(); togglePlayback(); }
    });

    let resizeTimer = null;
    window.addEventListener('resize', () => {
      window.clearTimeout(resizeTimer);
      resizeTimer = window.setTimeout(() => {
        const level = levelObj(currentN);
        const sol = level.solution;
        drawEdges(level, sol ? sol.parities[step] : 0, sol && step > 0 ? sol.steps[step - 1] : null);
      }, 80);
    });
    window.addEventListener('hashchange', () => {
      const n = readHashLevel();
      if (n && n !== currentN) renderLevel(n, { fromHash: true });
    });
  }

  function init() {
    renderGlobalStats();
    bindEvents();
    const hashN = readHashLevel();
    renderLevel(hashN || 1, { fromHash: !!hashN });
    renderLevelList();
  }

  init();
})();
