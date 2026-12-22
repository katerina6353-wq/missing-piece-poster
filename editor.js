'use strict';

const byId = (id) => document.getElementById(id);
const canvas = byId('poster');
const ctx = canvas.getContext('2d');
const stage = byId('stage');
const quote = byId('quote');
const typography = byId('typography');
const size = byId('size');
const format = byId('format');
const background = byId('background');
const customWidth = byId('width');
const customHeight = byId('height');
const removedCount = byId('removed-count');
const shownCount = byId('shown-count');
const showPieces = byId('pieces');
const arrangement = byId('arrangement');
let desiredRemoved;
let desiredShown = 3;
let layoutSeed = 1;
const presets = {
  landscape: [1800, 1200],
  square: [1600, 1600],
  portrait: [1600, 2000],
  story: [1080, 1920],
};
const edgeSigns = (column, row, salt) =>
  Math.sin(column * 127.1 + row * 311.7 + salt * 74.7) > 0 ? 1 : -1;
let image;
let anchor = {x: .59, y: .47};
let drag;
let photoArea;
let photoPosition = {x: .5, y: .5};
let fragmentPosition;
let fragmentHit;
let cutout;
const photoScaleInput = byId('photo-scale');
const modePicker = document.querySelector('.mode-picker');
const circleSize = byId('circle-size');
const circles = [];
const selectedCircles = new Set();
const selectedPieces = new Set();
const piecePositions = new Map();
const restoredPieces = new Set();
const scatteredHits = new Map();
const textByMode = {puzzle: [], circles: []};
const photoLayouts = {circles: {format: 'portrait', scale: '100', position: {x: .5, y: 1}}};
let mode = 'puzzle';
let blocks = textByMode.puzzle;
let newCircleSize = Number(circleSize.value);
let selected = {kind: 'cutout'};
const clamp = (value, min = 0, max = 1) => Math.max(min, Math.min(max, value));
let uploadVersion = 0;
let queued = false;

function edge(path, x, y, dx, dy, sign) {
  if (!sign) {
    path.lineTo(x + dx, y + dy);
    return;
  }
  const point = (t, n) => [x + dx * t - dy * n * sign, y + dy * t + dx * n * sign];
  path.lineTo(...point(.37, 0));
  path.bezierCurveTo(...point(.50, 0), ...point(.35, .10), ...point(.39, .17));
  path.bezierCurveTo(...point(.42, .26), ...point(.58, .26), ...point(.61, .17));
  path.bezierCurveTo(...point(.65, .10), ...point(.50, 0), ...point(.63, 0));
  path.lineTo(...point(1, 0));
}

function piece(c, r, cols, rows, dx, dy) {
  const x = c * dx, y = r * dy;
  const path = new Path2D();
  path.moveTo(x, y);
  edge(path, x, y, dx, 0, r ? edgeSigns(c, r, 1) : 0);
  edge(path, x + dx, y, 0, dy, c + 1 < cols ? edgeSigns(c + 1, r, 2) : 0);
  edge(path, x + dx, y + dy, -dx, 0, r + 1 < rows ? -edgeSigns(c, r + 1, 1) : 0);
  edge(path, x, y + dy, 0, -dy, c ? -edgeSigns(c, r, 2) : 0);
  path.closePath();
  return path;
}

function wrap(text, width) {
  const lines = [];
  for (const paragraph of text.split('\n')) {
    let line = '';
    for (const word of paragraph.trim().split(/\s+/u)) {
      const candidate = line ? line + ' ' + word : word;
      if (ctx.measureText(candidate).width <= width) {
        line = candidate;
        continue;
      }
      if (line) lines.push(line);
      line = '';
      for (const character of word) {
        if (line && ctx.measureText(line + character).width > width) {
          lines.push(line);
          line = '';
        }
        line += character;
      }
    }
    lines.push(line);
  }
  return lines;
}

function setCanvasSize() {
  if (!image) return;
  const ratio = image.naturalWidth / image.naturalHeight;
  const longest = Math.max(1600, Math.min(2400, Math.max(image.naturalWidth, image.naturalHeight)));
  let dimensions = presets[format.value];
  if (format.value === 'custom') {
    if (!customWidth.validity.valid || !customHeight.validity.valid || !customWidth.value || !customHeight.value) {
      byId('status').textContent = 'Введите ширину и высоту от 320 до 4096 px.';
      byId('save').disabled = true;
      return;
    }
    dimensions = [customWidth.valueAsNumber, customHeight.valueAsNumber];
  }
  const [width, height] = dimensions ?? [
    Math.max(1, Math.round(longest * Math.min(1, ratio))),
    Math.max(1, Math.round(longest * Math.min(1, 1 / ratio))),
  ];
  canvas.width = width;
  canvas.height = height;
  byId('dimensions').textContent = width + ' × ' + height;
  byId('status').textContent = '';
  byId('save').disabled = false;
  fit();
  schedule();
}

const fonts = {
  georgia: 'Georgia, serif',
  arial: 'Arial, sans-serif',
  times: '"Times New Roman", serif',
  verdana: 'Verdana, sans-serif',
  courier: '"Courier New", monospace',
};

function addAppearance(panel, targetName) {
  panel.append(byId('appearance-template').content.cloneNode(true));
  const font = panel.querySelector('select');
  const color = panel.querySelector('input');
  const reset = panel.querySelector('.auto-ink');
  font.setAttribute('aria-label', 'Шрифт — ' + targetName);
  color.setAttribute('aria-label', 'Цвет текста — ' + targetName);
  reset.setAttribute('aria-label', 'Автоматический цвет — ' + targetName);
  const appearance = {font, color, customColor: false};
  font.addEventListener('change', schedule);
  color.addEventListener('input', () => {
    appearance.customColor = true;
    reset.hidden = false;
    schedule();
  });
  reset.addEventListener('click', () => {
    appearance.customColor = false;
    reset.hidden = true;
    color.focus();
    schedule();
  });
  return appearance;
}

const quoteAppearance = addAppearance(byId('quote-appearance'), 'цитата');

function textInk(appearance, paper) {
  if (appearance.customColor) return appearance.color.value;
  const color = inkFor(paper);
  if (appearance.color.value !== color) appearance.color.value = color;
  return color;
}

function inkFor(color) {
  const channels = [1, 3, 5].map((start) => parseInt(color.slice(start, start + 2), 16) / 255)
    .map((value) => value <= .04045 ? value / 12.92 : ((value + .055) / 1.055) ** 2.4);
  const luminance = channels[0] * .2126 + channels[1] * .7152 + channels[2] * .0722;
  return luminance > .179 ? '#171916' : '#ffffff';
}

function randomAt(index, salt) {
  const value = Math.sin(index * 127.1 + salt * 311.7 + layoutSeed * 53.2) * 43758.5453;
  return value - Math.floor(value);
}

function removedCells(text, left, top, cols, rows, holeCols, holeRows) {
  const minimum = holeCols * holeRows;
  const maximum = Math.min(cols * rows, minimum + 40);
  const total = text ? Math.min(maximum, Math.max(minimum, desiredRemoved ?? minimum + 3)) : 0;
  removedCount.min = minimum;
  removedCount.max = maximum;
  removedCount.value = total || minimum;
  removedCount.disabled = !text;
  byId('removed-value').textContent = total;
  byId('removed-hint').textContent = text ? 'Минимум для этого текста — ' + minimum : 'Добавьте текст, чтобы снять детали.';
  shownCount.max = Math.max(1, total);
  shownCount.value = Math.min(desiredShown, Math.max(1, total));
  shownCount.disabled = !text;
  byId('shown-value').textContent = text ? shownCount.value : '0';
  arrangement.disabled = !text;
  byId('shuffle').disabled = !text;
  if (!text) return new Set();

  const cells = [];
  const centerX = left + (holeCols - 1) / 2;
  const centerY = top + (holeRows - 1) / 2;
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      const gap = Math.max(left - c, c - left - holeCols + 1, 0) +
        Math.max(top - r, r - top - holeRows + 1, 0);
      const stagger = (Math.sin(c * 21.8 + r * 13.7) + 1) * .05;
      const distance = Math.abs(c - centerX) / holeCols + Math.abs(r - centerY) / holeRows;
      cells.push({key: r * cols + c, rank: gap * 10 + distance / (gap + 1) + stagger});
    }
  }
  cells.sort((a, b) => a.rank - b.rank);
  return new Set(cells.slice(0, total).map(({key}) => key));
}

function displayAreas(w, h, hole, dx, dy) {
  const {x, y} = photoArea;
  const margins = [
    {x: -x, y: h, w: canvas.width, h: canvas.height - y - h, minimum: dy},
    {x: -x, y: -y, w: canvas.width, h: y, minimum: dy},
    {x: w, y: 0, w: canvas.width - x - w, h, minimum: dx},
    {x: -x, y: 0, w: x, h, minimum: dx},
  ].filter((area) => Math.min(area.w, area.h) >= area.minimum * .35);
  if (margins.length) return margins.sort((a, b) => b.w * b.h - a.w * a.h);

  const areas = [
    {x: 0, y: hole.bottom, w, h: h - hole.bottom},
    {x: 0, y: 0, w, h: hole.top},
    {x: hole.right, y: hole.top, w: w - hole.right, h: hole.bottom - hole.top},
    {x: 0, y: hole.top, w: hole.left, h: hole.bottom - hole.top},
  ];
  return areas.sort((a, b) => b.w * b.h - a.w * a.h).slice(0, 1);
}

function draw(exporting = false) {
  if (!image) return;
  fragmentHit = undefined;
  cutout = undefined;
  scatteredHits.clear();
  const paper = background.value;
  const photoScale = Math.min(canvas.width / image.naturalWidth, canvas.height / image.naturalHeight) * Number(photoScaleInput.value) / 100;
  const w = image.naturalWidth * photoScale, h = image.naturalHeight * photoScale;
  const x = (canvas.width - w) * photoPosition.x, y = (canvas.height - h) * photoPosition.y;
  photoArea = {x, y, w, h};
  placeResizeHandle();
  ctx.fillStyle = paper;
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  if (mode === 'circles') {
    drawCircles(paper, exporting);
    drawTextBlocks(paper);
    return;
  }
  ctx.save();
  ctx.translate(x, y);
  const unit = Math.min(w, h);
  const count = [24, 20, 16, 12, 9][Number(size.value)];
  const cols = Math.min(80, Math.round(count * w / unit)), rows = Math.min(80, Math.round(count * h / unit));
  const dx = w / cols, dy = h / rows;
  const title = typography.value === 'title';
  const text = quote.value.trim().replace(/\n{2,}/g, '\n');
  let typeSize = unit * (title ? .083 : .060);
  let lines, lineHeight;
  do {
    ctx.font = (title ? 'bold ' : 'italic ') + typeSize + 'px ' + fonts[quoteAppearance.font.value];
    lineHeight = typeSize * 1.12;
    lines = wrap(text, w * .66 - dx * .55);
    if (lines.length * lineHeight <= h * .59) break;
    typeSize *= .90;
  } while (typeSize > 1);

  const widest = Math.max(...lines.map((line) => ctx.measureText(line).width));
  const holeCols = Math.min(cols - 2, Math.max(2, Math.ceil((widest + Math.max(unit * .08, dx * .8)) / dx)));
  const holeRows = Math.min(rows - 2, Math.max(2, Math.ceil((lines.length * lineHeight + Math.max(unit * .07, dy * .8)) / dy)));
  const left = Math.max(1, Math.min(cols - holeCols - 1, Math.round(anchor.x * cols - holeCols / 2)));
  const top = Math.max(1, Math.min(rows - holeRows - 1, Math.round(anchor.y * rows - holeRows / 2)));
  const cx = (left + holeCols / 2) * dx, cy = (top + holeRows / 2) * dy;
  const hidden = removedCells(text, left, top, cols, rows, holeCols, holeRows);
  const removed = new Path2D();
  const loose = new Map();
  let restoredUnderText = false;
  ctx.drawImage(image, 0, 0, w, h);
  ctx.lineWidth = Math.max(.8, unit * .00125);
  ctx.strokeStyle = 'rgba(25,24,19,.23)';

  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      const path = piece(c, r, cols, rows, dx, dy);
      const key = r * cols + c;
      const id = cols + ':' + rows + ':' + key;
      const isRemoved = hidden.has(key);
      const restored = isRemoved && restoredPieces.has(id);
      if (isRemoved && showPieces.checked) loose.set(key, {id, path, c, r, restored});
      if (isRemoved && !restored) {
        removed.addPath(path);
      } else {
        ctx.stroke(path);
        restoredUnderText ||= restored && c >= left && c < left + holeCols && r >= top && r < top + holeRows;
      }
    }
  }

  if (!text) {
    ctx.restore();
    drawTextBlocks(paper);
    return;
  }
  ctx.fillStyle = paper;
  ctx.fill(removed);
  cutout = removed;
  ctx.fillStyle = textInk(quoteAppearance, paper);
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.save();
  ctx.strokeStyle = paper;
  ctx.lineWidth = Math.max(.5, typeSize * .10);
  ctx.lineJoin = 'round';
  lines.forEach((line, index) => {
    const baseline = cy + (index - (lines.length - 1) / 2) * lineHeight;
    if (restoredUnderText) ctx.strokeText(line, cx, baseline);
    ctx.fillText(line, cx, baseline);
  });
  ctx.restore();

  if (loose.size) {
    const displayCount = Number(shownCount.value);
    if (arrangement.value === 'cluster') {
      const cluster = [];
      // Expand through edge-neighbors so every displayed piece stays attached.
      const centerKey = Math.floor(cy / dy) * cols + Math.floor(cx / dx);
      const firstKey = loose.get(centerKey)?.restored
        ? [...loose.entries()].find(([, cell]) => !cell.restored)?.[0]
        : centerKey;
      const queue = [firstKey];
      const visited = new Set(queue);
      for (let index = 0; index < queue.length && cluster.length < displayCount; index++) {
        const key = queue[index];
        const cell = loose.get(key);
        if (!cell || cell.restored) continue;
        cluster.push(cell);
        const neighbors = [key - cols, key + cols];
        if (cell.c > 0) neighbors.push(key - 1);
        if (cell.c < cols - 1) neighbors.push(key + 1);
        for (const next of neighbors) {
          if (!visited.has(next) && loose.has(next)) {
            visited.add(next);
            queue.push(next);
          }
        }
      }
      if (cluster.length) drawCluster(cluster, dx, dy, w, h, unit);
    } else {
      const pieces = [...loose.entries()].sort(([a], [b]) => randomAt(a, 1) - randomAt(b, 1))
        .slice(0, displayCount).map(([, cell]) => cell);
      scatterPieces(pieces, dx, dy, w, h, unit);
    }
  }
  ctx.restore();
  drawTextBlocks(paper);

  function scatterPieces(pieces, dx, dy, w, h, unit) {
    const areas = displayAreas(w, h, holeBounds(), dx, dy);
    for (const [slot, area] of areas.entries()) {
      const group = pieces.filter((_, index) => index % areas.length === slot);
      if (!group.length) continue;
      const columns = Math.min(group.length, Math.ceil(Math.sqrt(group.length * area.w / area.h)));
      const rows = Math.ceil(group.length / columns);
      const cellW = area.w / columns, cellH = area.h / rows;
      const scale = Math.min(1.2, Math.min(cellW, cellH) * .81 / Math.hypot(dx, dy));
      group.forEach(({id, path, c, r, restored}, index) => {
        if (restored) return;
        const key = index * areas.length + slot;
        const position = piecePositions.get(id);
        const angle = position?.angle ?? (randomAt(key, 4) - .5) * 1.05;
        const pieceScale = position?.scale ?? scale;
        const radius = Math.hypot(dx, dy) * pieceScale * .75;
        const defaultX = area.x + (index % columns + .5 + (randomAt(key, 2) - .5) * .19) * cellW;
        const defaultY = area.y + (Math.floor(index / columns) + .5 + (randomAt(key, 3) - .5) * .19) * cellH;
        const marginX = Math.min(radius, canvas.width / 2);
        const marginY = Math.min(radius, canvas.height / 2);
        const x = clamp(position ? position.x * canvas.width : photoArea.x + defaultX, marginX, canvas.width - marginX);
        const y = clamp(position ? position.y * canvas.height : photoArea.y + defaultY, marginY, canvas.height - marginY);
        const sourceX = (c + .5) * dx, sourceY = (r + .5) * dy;
        const transform = new DOMMatrix().translate(x, y).rotate(angle * 180 / Math.PI)
          .scale(pieceScale).translate(-sourceX, -sourceY);
        const hit = new Path2D();
        hit.addPath(path, transform);
        scatteredHits.set(id, {hit, x, y, radius, scale: pieceScale, angle});
        drawFragment(path, w, h, unit, x - photoArea.x, y - photoArea.y, sourceX, sourceY, pieceScale, angle);
        if (!exporting && selectedPieces.has(id)) {
          ctx.save();
          ctx.translate(-photoArea.x, -photoArea.y);
          const stroke = canvas.width / Math.max(1, canvas.clientWidth);
          ctx.lineWidth = stroke * 3;
          ctx.strokeStyle = '#fff';
          ctx.stroke(hit);
          ctx.lineWidth = stroke;
          ctx.strokeStyle = '#171715';
          ctx.stroke(hit);
          ctx.restore();
        }
      });
    }
  }

  function drawCluster(cluster, dx, dy, w, h, unit) {
    const path = new Path2D();
    for (const cell of cluster) path.addPath(cell.path);
    const columns = cluster.map(({c}) => c);
    const rows = cluster.map(({r}) => r);
    const left = Math.min(...columns), right = Math.max(...columns) + 1;
    const top = Math.min(...rows), bottom = Math.max(...rows) + 1;
    const [area] = displayAreas(w, h, holeBounds(), dx, dy);
    const scale = fragmentPosition?.scale ?? Math.min(1.25, area.w * .86 / ((right - left + .6) * dx),
      area.h * .78 / ((bottom - top + .6) * dy));
    const halfW = (right - left + .6) * dx * scale / 2;
    const halfH = (bottom - top + .6) * dy * scale / 2;
    const centerX = fragmentPosition
      ? clamp(fragmentPosition.x * canvas.width, halfW, canvas.width - halfW)
      : x + area.x + area.w / 2;
    const centerY = fragmentPosition
      ? clamp(fragmentPosition.y * canvas.height, halfH, canvas.height - halfH)
      : y + area.y + area.h / 2;
    const sourceX = (left + right) * dx / 2, sourceY = (top + bottom) * dy / 2;
    fragmentHit = {path, centerX, centerY, sourceX, sourceY, scale};
    drawFragment(path, w, h, unit, centerX - x, centerY - y, sourceX, sourceY, scale, 0, cluster);
  }

  function holeBounds() {
    return {
      left: Math.max(0, (left - .3) * dx), right: Math.min(w, (left + holeCols + .3) * dx),
      top: Math.max(0, (top - .3) * dy), bottom: Math.min(h, (top + holeRows + .3) * dy),
    };
  }

  function drawFragment(path, w, h, unit, x, y, sourceX, sourceY, scale, angle, cluster) {
    ctx.save();
    ctx.translate(x, y);
    ctx.rotate(angle);
    ctx.scale(scale, scale);
    ctx.translate(-sourceX, -sourceY);
    ctx.shadowColor = '#1a1c174d';
    ctx.shadowBlur = unit * .006;
    ctx.shadowOffsetY = unit * .003;
    ctx.fillStyle = paper;
    ctx.fill(path);
    ctx.shadowColor = 'transparent';
    ctx.clip(path);
    ctx.drawImage(image, 0, 0, w, h);
    if (cluster) {
      for (const cell of cluster) ctx.stroke(cell.path);
    }
    ctx.restore();
  }
}

function circleRadius(circle) {
  return Math.min(photoArea.w, photoArea.h) * circle.diameter / 200;
}

function discCenter(circle) {
  const r = circleRadius(circle);
  return {x: clamp(circle.x * canvas.width, r, canvas.width - r),
    y: clamp(circle.y * canvas.height, r, canvas.height - r)};
}

function circlePath(x, y, radius) {
  const path = new Path2D();
  path.arc(x, y, radius, 0, Math.PI * 2);
  return path;
}

function drawCircles(paper, exporting) {
  const {x, y, w, h} = photoArea;
  ctx.drawImage(image, x, y, w, h);
  ctx.save();
  ctx.beginPath();
  ctx.rect(x, y, w, h);
  ctx.clip();
  ctx.fillStyle = paper;
  for (const circle of circles) {
    ctx.fill(circlePath(x + circle.u * w, y + circle.v * h, circleRadius(circle)));
  }
  ctx.restore();

  for (const circle of circles) {
    const center = discCenter(circle);
    const radius = circleRadius(circle);
    const path = circlePath(center.x, center.y, radius);
    ctx.save();
    ctx.fillStyle = paper;
    ctx.shadowColor = '#1717153d';
    ctx.shadowOffsetY = radius * .10;
    ctx.shadowBlur = radius * .14;
    ctx.fill(path);
    ctx.shadowColor = 'transparent';
    ctx.clip(path);
    ctx.drawImage(image, center.x - circle.u * w, center.y - circle.v * h, w, h);
    ctx.restore();

    if (!exporting && selectedCircles.has(circle)) {
      ctx.save();
      const stroke = canvas.width / Math.max(1, canvas.clientWidth);
      ctx.lineWidth = stroke * 3;
      ctx.strokeStyle = '#fff';
      ctx.stroke(path);
      ctx.lineWidth = stroke;
      ctx.strokeStyle = '#171715';
      ctx.stroke(path);
      ctx.restore();
    }
  }
}

function initialDiscPosition(circle) {
  const {x, y, w, h} = photoArea;
  const r = circleRadius(circle);
  const fields = [
    {x: 0, y: 0, w: canvas.width, h: y},
    {x: 0, y: y + h, w: canvas.width, h: canvas.height - y - h},
    {x: 0, y, w: x, h},
    {x: x + w, y, w: canvas.width - x - w, h},
  ].filter((field) => Math.min(field.w, field.h) >= r * 2)
    .sort((a, b) => b.w * b.h - a.w * a.h);
  for (const field of fields) {
    const columns = Math.max(1, Math.floor(field.w / (r * 2.45)));
    const rows = Math.max(1, Math.floor(field.h / (r * 2.45)));
    for (let slot = 0; slot < columns * rows; slot++) {
      const px = field.x + (slot % columns + .5) * field.w / columns;
      const py = field.y + (Math.floor(slot / columns) + .5) * field.h / rows;
      if (circles.every((other) => {
        const center = discCenter(other);
        return Math.hypot(center.x - px, center.y - py) >= r + circleRadius(other);
      })) return {x: px / canvas.width, y: py / canvas.height};
    }
  }
  const px = x + circle.u * w;
  const py = y + circle.v * h;
  return {x: clamp(r * 2.4 + (px < canvas.width / 2 ? px : px - r * 4.8), r, canvas.width - r) / canvas.width,
    y: clamp(py + r * 1.1, r, canvas.height - r) / canvas.height};
}

function updateCircleSelection() {
  const last = [...selectedCircles].at(-1);
  selected = {kind: last ? 'circle' : 'photo'};
  circleSize.value = last?.diameter ?? newCircleSize;
  byId('circle-value').textContent = circleSize.value + '%';
  schedule();
}

function selectCircle(circle, extend = false) {
  if (!extend) selectedCircles.clear();
  if (circle) {
    if (selectedCircles.has(circle)) selectedCircles.delete(circle);
    else selectedCircles.add(circle);
  }
  updateCircleSelection();
}

function addCircle(point) {
  const {x, y, w, h} = photoArea;
  const circle = {u: clamp((point.x - x) / w), v: clamp((point.y - y) / h), diameter: newCircleSize};
  Object.assign(circle, initialDiscPosition(circle));
  circle.initialX = circle.x;
  circle.initialY = circle.y;
  circles.push(circle);
  selectCircle(circle);
}

function removeSelectedCircles() {
  for (let index = circles.length - 1; index >= 0; index--) {
    if (selectedCircles.has(circles[index])) circles.splice(index, 1);
  }
  selectCircle();
}

circleSize.addEventListener('input', () => {
  const diameter = Number(circleSize.value);
  if (!selectedCircles.size) newCircleSize = diameter;
  for (const circle of selectedCircles) circle.diameter = diameter;
  byId('circle-value').textContent = diameter + '%';
  schedule();
});
document.addEventListener('keydown', (event) => {
  const pieces = mode === 'puzzle' && [...selectedPieces].some((id) => scatteredHits.has(id));
  if ((!pieces && (mode !== 'circles' || !selectedCircles.size)) || event.isComposing ||
      event.ctrlKey || event.metaKey || event.altKey || event.shiftKey) return;
  if (event.key !== 'Delete' && event.key !== 'Backspace') return;
  const target = event.target;
  if (target.isContentEditable || target.matches('textarea, select, input:not([type="range"])')) return;
  event.preventDefault();
  if (!pieces) {
    removeSelectedCircles();
    return;
  }
  for (const id of selectedPieces) {
    if (!scatteredHits.has(id)) continue;
    restoredPieces.add(id);
    piecePositions.delete(id);
  }
  selectedPieces.clear();
  selected = {kind: 'cutout'};
  schedule();
});

modePicker.addEventListener('change', (event) => {
  photoLayouts[mode] = {format: format.value, scale: photoScaleInput.value, position: photoPosition};
  mode = event.target.value;
  selectedPieces.clear();
  const circular = mode === 'circles';
  const layout = photoLayouts[mode];
  format.value = layout.format;
  byId('custom-size').hidden = format.value !== 'custom';
  photoScaleInput.value = layout.scale;
  photoPosition = layout.position;
  blocks = textByMode[mode];
  byId('text-blocks').replaceChildren(...blocks.map((block) => block.panel));
  byId('puzzle-tools').hidden = circular;
  byId('circle-tools').hidden = !circular;
  byId('text-title').textContent = circular ? 'Текст поверх постера' : 'Текст на полях';
  const hint = circular ? 'Клик по фото вырезает круг. Shift + клик добавляет круг к выделению. Delete возвращает выбранные круги в фото.'
    : 'Перетаскивайте элементы, тяните за угол фото для изменения размера';
  byId('canvas-hint').textContent = hint;
  canvas.setAttribute('aria-label', hint);
  canvas.classList.toggle('circle-mode', circular);
  selectCircle();
  if (!circular) selected = {kind: 'cutout'};
  updatePhotoScale();
  setCanvasSize();
});

function drawTextBlocks(paper) {
  const unit = Math.min(canvas.width, canvas.height);
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  for (const block of blocks) {
    const fontSize = unit * Number(block.size.value) / 1000;
    ctx.font = fontSize + 'px ' + fonts[block.appearance.font.value];
    ctx.fillStyle = textInk(block.appearance, paper);
    const lines = wrap(block.input.value.trim() || 'Текст', canvas.width * .76);
    const halfW = Math.max(...lines.map((line) => ctx.measureText(line).width)) / 2 + fontSize * .18;
    const lineHeight = fontSize * 1.18;
    const halfH = lines.length * lineHeight / 2;
    const x = clamp(block.x * canvas.width, halfW, canvas.width - halfW);
    const y = halfH > canvas.height / 2 ? canvas.height / 2 : clamp(block.y * canvas.height, halfH, canvas.height - halfH);
    block.hit = {x, y, halfW, halfH};
    lines.forEach((line, index) => ctx.fillText(line, x, y + (index - (lines.length - 1) / 2) * lineHeight));
  }
}

byId('add-text').addEventListener('click', () => {
  if (!photoArea) return;
  const {x, y, w, h} = photoArea;
  if (mode === 'circles') {
    addBlock((x + w / 2) / canvas.width, (y + h * Math.max(.18, .80 - blocks.length * .12)) / canvas.height);
    return;
  }
  const margins = [
    {space: y, x: .5, y: y / canvas.height / 2},
    {space: canvas.height - y - h, x: .5, y: (y + h + canvas.height) / canvas.height / 2},
    {space: x, x: x / canvas.width / 2, y: .5},
    {space: canvas.width - x - w, x: (x + w + canvas.width) / canvas.width / 2, y: .5},
  ].sort((a, b) => b.space - a.space);
  if (!margins[0].space || Number(photoScaleInput.value) === 100 && margins[0].space < Math.min(canvas.width, canvas.height) * .08) {
    photoScaleInput.value = 82;
    updatePhotoScale();
    draw();
    return addBlock(.5, photoArea.y > 0 ? photoArea.y / canvas.height / 2 : (photoArea.h + canvas.height) / canvas.height / 2);
  }
  const available = margins.filter(({space}) => space > 8);
  const clear = available.filter(({x, y}) => !fragmentHit ||
    Math.hypot(x * canvas.width - fragmentHit.centerX, y * canvas.height - fragmentHit.centerY) > Math.min(w, h) * .2);
  const choices = clear.length ? clear : available;
  const position = choices[blocks.length % choices.length] ?? margins[0];
  addBlock(position.x, position.y);
});

function addBlock(x, y) {
  const panel = byId('text-template').content.firstElementChild.cloneNode(true);
  const input = panel.querySelector('textarea');
  const size = panel.querySelector('input');
  mountRuler(size);
  input.value = 'Текст';
  const appearance = addAppearance(panel.querySelector('.text-appearance'), 'текстовый блок');
  const block = {panel, input, size, appearance, x, y, initialX: x, initialY: y};
  blocks.push(block);
  if (mode === 'circles') selectCircle();
  selected = {kind: 'text', block};
  byId('text-blocks').append(panel);
  input.addEventListener('input', schedule);
  size.addEventListener('input', schedule);
  panel.querySelector('.remove-text').addEventListener('click', () => {
    blocks.splice(blocks.indexOf(block), 1);
    if (selected.block === block) selected = {kind: 'cutout'};
    panel.remove();
    schedule();
  });
  input.select();
  schedule();
}

function updatePhotoScale() {
  byId('scale-value').textContent = photoScaleInput.value + '%';
  schedule();
}

photoScaleInput.addEventListener('input', updatePhotoScale);

function schedule() {
  if (queued) return;
  queued = true;
  requestAnimationFrame(() => {
    queued = false;
    draw();
  });
}

function fit() {
  const padding = parseFloat(getComputedStyle(stage).paddingLeft) * 2;
  const scale = Math.min((stage.clientWidth - padding) / canvas.width, (stage.clientHeight - padding) / canvas.height);
  canvas.style.width = Math.max(1, scale * canvas.width) + 'px';
  canvas.style.height = Math.max(1, scale * canvas.height) + 'px';
  placeResizeHandle();
}

async function loadImage(url, name) {
  const version = ++uploadVersion;
  const next = new Image();
  next.src = url;
  try {
    await next.decode();
    if (version !== uploadVersion) return;
    image = next;
    circles.length = 0;
    selectedPieces.clear();
    piecePositions.clear();
    restoredPieces.clear();
    if (mode === 'circles') selectCircle();
    byId('file-name').textContent = name;
    setCanvasSize();
  } catch {
    if (version === uploadVersion) byId('status').textContent = 'Не удалось открыть фото. Попробуйте PNG, JPG или WebP.';
  } finally {
    if (url.startsWith('blob:')) URL.revokeObjectURL(url);
  }
}

function upload(file) {
  if (!file) return;
  byId('status').textContent = 'Открываем фото…';
  loadImage(URL.createObjectURL(file), file.name);
}

byId('photo').addEventListener('change', (event) => {
  upload(event.target.files[0]);
  event.target.value = '';
});
stage.addEventListener('dragover', (event) => {
  event.preventDefault();
  stage.classList.add('dragover');
});
stage.addEventListener('dragleave', (event) => {
  if (!stage.contains(event.relatedTarget)) stage.classList.remove('dragover');
});
stage.addEventListener('drop', (event) => {
  event.preventDefault();
  stage.classList.remove('dragover');
  upload(event.dataTransfer.files[0]);
});
for (const control of [quote, typography, background]) control.addEventListener('input', schedule);
removedCount.addEventListener('input', () => {
  desiredRemoved = Number(removedCount.value);
  restoredPieces.clear();
  schedule();
});
shownCount.addEventListener('input', () => {
  desiredShown = Number(shownCount.value);
  schedule();
});
showPieces.addEventListener('change', () => {
  byId('pieces-settings').hidden = !showPieces.checked;
  schedule();
});
arrangement.addEventListener('change', () => {
  selectedPieces.clear();
  byId('shuffle').hidden = arrangement.value !== 'scatter';
  byId('piece-hint').hidden = arrangement.value !== 'scatter';
  schedule();
});
byId('shuffle').addEventListener('click', () => {
  layoutSeed++;
  piecePositions.clear();
  schedule();
});
format.addEventListener('change', () => {
  byId('custom-size').hidden = format.value !== 'custom';
  setCanvasSize();
});
for (const input of [customWidth, customHeight]) input.addEventListener('input', setCanvasSize);
size.addEventListener('input', () => {
  const name = ['Очень мелкие', 'Мелкие', 'Средние', 'Крупные', 'Очень крупные'][size.value];
  byId('size-label').textContent = name;
  size.setAttribute('aria-valuetext', name);
  schedule();
});

const resizeHandle = byId('resize-photo');
let photoResize;

function placeResizeHandle() {
  if (!photoArea) return;
  const preview = canvas.getBoundingClientRect();
  const frame = stage.getBoundingClientRect();
  const {x, y, w, h} = photoArea;
  resizeHandle.style.left = (preview.left - frame.left - stage.clientLeft + (x + w) * preview.width / canvas.width - 9) + 'px';
  resizeHandle.style.top = (preview.top - frame.top - stage.clientTop + (y + h) * preview.height / canvas.height - 9) + 'px';
  resizeHandle.hidden = false;
}

function resizeFrom(origin, percent) {
  const next = clamp(Math.round(percent), Number(photoScaleInput.min), Number(photoScaleInput.max));
  if (next === Number(photoScaleInput.value)) return;
  const ratio = next / origin.percent;
  const availableX = canvas.width - origin.w * ratio;
  const availableY = canvas.height - origin.h * ratio;
  photoPosition = {x: availableX > .01 ? clamp(origin.x / availableX) : photoPosition.x,
    y: availableY > .01 ? clamp(origin.y / availableY) : photoPosition.y};
  photoScaleInput.value = next;
  updatePhotoScale();
}

resizeHandle.addEventListener('pointerdown', (event) => {
  if (!photoArea || !event.isPrimary || event.button !== 0) return;
  if (mode === 'circles') selectCircle();
  selected = {kind: 'photo'};
  photoResize = {...photoArea, point: canvasPoint(event), percent: Number(photoScaleInput.value), id: event.pointerId};
  resizeHandle.setPointerCapture(event.pointerId);
});
resizeHandle.addEventListener('pointermove', (event) => {
  if (photoResize?.id !== event.pointerId) return;
  const point = canvasPoint(event);
  const {w, h, percent} = photoResize;
  const change = ((point.x - photoResize.point.x) * w + (point.y - photoResize.point.y) * h) / (w * w + h * h);
  resizeFrom(photoResize, percent * (1 + change));
});
resizeHandle.addEventListener('lostpointercapture', () => { photoResize = undefined; });
resizeHandle.addEventListener('keydown', (event) => {
  const step = {ArrowDown: 2, ArrowRight: 2, ArrowUp: -2, ArrowLeft: -2}[event.key];
  if (!step || !photoArea) return;
  event.preventDefault();
  const percent = Number(photoScaleInput.value);
  resizeFrom({...photoArea, percent}, percent + step);
});

function targetAt(x, y) {
  for (const block of [...blocks].reverse()) {
    const hit = block.hit;
    if (hit && Math.abs(x - hit.x) <= hit.halfW && Math.abs(y - hit.y) <= hit.halfH) {
      return {kind: 'text', block};
    }
  }
  if (mode === 'circles') {
    for (let index = circles.length - 1; index >= 0; index--) {
      const circle = circles[index];
      const center = discCenter(circle);
      if (Math.hypot(x - center.x, y - center.y) <= circleRadius(circle)) return {kind: 'circle', circle};
    }
    const area = photoArea;
    if (x >= area.x && x <= area.x + area.w && y >= area.y && y <= area.y + area.h) {
      for (let index = circles.length - 1; index >= 0; index--) {
        const circle = circles[index];
        if (Math.hypot(x - area.x - circle.u * area.w, y - area.y - circle.v * area.h) <= circleRadius(circle)) {
          return {kind: 'hole', circle};
        }
      }
      return {kind: 'photo'};
    }
    return;
  }
  for (const [id, piece] of [...scatteredHits].reverse()) {
    if (ctx.isPointInPath(piece.hit, x, y)) return {kind: 'piece', id};
  }
  const fragment = fragmentHit;
  if (fragment && ctx.isPointInPath(fragment.path,
    (x - fragment.centerX) / fragment.scale + fragment.sourceX,
    (y - fragment.centerY) / fragment.scale + fragment.sourceY)) return {kind: 'fragment'};
  const localX = x - photoArea.x, localY = y - photoArea.y;
  if (cutout && ctx.isPointInPath(cutout, localX, localY)) return {kind: 'cutout'};
  if (localX >= 0 && localY >= 0 && localX <= photoArea.w && localY <= photoArea.h) return {kind: 'photo'};
}

function positionFor(target) {
  if (target.kind === 'piece') {
    const members = [...selectedPieces].filter((id) => scatteredHits.has(id))
      .map((id) => ({id, ...scatteredHits.get(id)}));
    return members.length ? {members} : undefined;
  }
  if (target.kind === 'circle') {
    return {members: [...selectedCircles].map((circle) => ({
      circle, ...discCenter(circle), radius: circleRadius(circle),
    }))};
  }
  if (target.kind === 'text') {
    const {hit} = target.block;
    return hit && {x: hit.x / canvas.width, y: hit.y / canvas.height, w: canvas.width, h: canvas.height};
  }
  if (target.kind === 'fragment') {
    return fragmentHit && {x: fragmentHit.centerX / canvas.width, y: fragmentHit.centerY / canvas.height, w: canvas.width, h: canvas.height};
  }
  if (target.kind === 'photo') {
    return {...photoPosition, w: canvas.width - photoArea.w, h: canvas.height - photoArea.h};
  }
  return {...anchor, w: photoArea.w, h: photoArea.h};
}

function move(target, origin, dx, dy) {
  if (target.kind === 'circle' || target.kind === 'piece') {
    for (const {x, y, radius} of origin.members) {
      const marginX = Math.min(radius, canvas.width / 2), marginY = Math.min(radius, canvas.height / 2);
      dx = clamp(dx, marginX - x, canvas.width - marginX - x);
      dy = clamp(dy, marginY - y, canvas.height - marginY - y);
    }
    for (const {circle, id, x, y, scale, angle} of origin.members) {
      const position = {x: (x + dx) / canvas.width, y: (y + dy) / canvas.height};
      if (circle) Object.assign(circle, position);
      else piecePositions.set(id, {...position, scale, angle});
    }
    schedule();
    return;
  }
  const x = origin.w > .01 ? clamp(origin.x + dx / origin.w) : origin.x;
  const y = origin.h > .01 ? clamp(origin.y + dy / origin.h) : origin.y;
  if (target.kind === 'photo') photoPosition = {x, y};
  if (target.kind === 'cutout') anchor = {x, y};
  if (target.kind === 'fragment') fragmentPosition = {x, y, scale: fragmentPosition?.scale ?? fragmentHit.scale};
  if (target.kind === 'text') Object.assign(target.block, {x, y});
  schedule();
}

function canvasPoint(event) {
  const rect = canvas.getBoundingClientRect();
  return {x: (event.clientX - rect.left) * canvas.width / rect.width,
    y: (event.clientY - rect.top) * canvas.height / rect.height};
}

canvas.addEventListener('pointerdown', (event) => {
  if (!photoArea || !event.isPrimary || event.button !== 0) return;
  const point = canvasPoint(event);
  const target = targetAt(point.x, point.y);
  if (mode === 'puzzle') {
    if (target?.kind === 'piece') {
      if (event.shiftKey && selectedPieces.has(target.id)) selectedPieces.delete(target.id);
      else {
        if (!event.shiftKey && !selectedPieces.has(target.id)) selectedPieces.clear();
        selectedPieces.add(target.id);
      }
      selected = {kind: 'piece'};
      schedule();
      if (event.shiftKey) return;
    } else {
      selectedPieces.clear();
      schedule();
    }
  }
  if (!target) {
    if (mode === 'circles') selectCircle();
    return;
  }
  if (target.circle) {
    if (event.shiftKey || !selectedCircles.has(target.circle)) selectCircle(target.circle, event.shiftKey);
    if (event.shiftKey || target.kind === 'hole') return;
  } else if (mode === 'circles') {
    selectCircle();
  }
  selected = target;
  drag = {point, origin: positionFor(target), target, id: event.pointerId};
  canvas.setPointerCapture(event.pointerId);
  canvas.classList.add('grabbing');
});
canvas.addEventListener('pointermove', (event) => {
  if (drag?.id !== event.pointerId || drag.target.kind === 'fragment' && !fragmentHit) return;
  const point = canvasPoint(event);
  if (mode === 'circles' && drag.target.kind === 'photo' && !drag.moved) {
    const rect = canvas.getBoundingClientRect();
    const distance = Math.hypot((point.x - drag.point.x) * rect.width / canvas.width,
      (point.y - drag.point.y) * rect.height / canvas.height);
    if (distance < 5) return;
    drag.moved = true;
  }
  move(drag.target, drag.origin, point.x - drag.point.x, point.y - drag.point.y);
});
canvas.addEventListener('pointerup', (event) => {
  if (mode === 'circles' && drag?.id === event.pointerId && drag.target.kind === 'photo' && !drag.moved) {
    addCircle(drag.point);
  }
});
canvas.addEventListener('lostpointercapture', () => {
  drag = undefined;
  canvas.classList.remove('grabbing');
});
canvas.addEventListener('keydown', (event) => {
  if (mode === 'circles') {
    if (event.key === 'Escape') selectCircle();
    if ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === 'a') {
      event.preventDefault();
      for (const circle of circles) selectedCircles.add(circle);
      updateCircleSelection();
      return;
    }
  }
  if (mode === 'puzzle' && scatteredHits.size) {
    if (event.key === 'Escape') {
      selectedPieces.clear();
      schedule();
    }
    if ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === 'a') {
      event.preventDefault();
      for (const id of scatteredHits.keys()) selectedPieces.add(id);
      selected = {kind: 'piece'};
      schedule();
      return;
    }
  }
  const shift = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1]}[event.key];
  if (!shift || !photoArea) return;
  const origin = positionFor(selected);
  if (!origin) return;
  event.preventDefault();
  const step = Math.min(canvas.width, canvas.height) * (selected.kind === 'cutout' ? .055 : .02);
  move(selected, origin, shift[0] * step, shift[1] * step);
});
byId('recenter').addEventListener('click', () => {
  anchor = {x: .5, y: .5};
  photoPosition = {x: .5, y: .5};
  fragmentPosition = undefined;
  piecePositions.clear();
  if (mode === 'circles') {
    for (const circle of circles) {
      circle.x = circle.initialX;
      circle.y = circle.initialY;
    }
  }
  for (const block of blocks) {
    block.x = block.initialX;
    block.y = block.initialY;
  }
  schedule();
});
byId('save').addEventListener('click', () => {
  draw(true);
  canvas.toBlob((blob) => {
    if (!blob) {
      byId('status').textContent = 'Не удалось сохранить PNG. Попробуйте ещё раз.';
      return;
    }
    const link = document.createElement('a');
    link.href = URL.createObjectURL(blob);
    link.download = 'fragment.png';
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 10000);
  }, 'image/png');
  schedule();
});
function mountRuler(input, output) {
  const ruler = document.createElement('span');
  ruler.className = 'fragment-ruler';
  const ticks = document.createElement('span');
  ticks.className = 'fragment-ticks';
  ticks.setAttribute('aria-hidden', 'true');
  const value = document.createElement('span');
  value.className = 'fragment-value';
  value.setAttribute('aria-hidden', 'true');
  for (let index = 0; index < 23; index++) {
    const distance = Math.abs(index - 11) / 11;
    const tick = document.createElement('i');
    tick.style.setProperty('--tick', (8 + 22 * (1 - distance)) + 'px');
    tick.style.setProperty('--opacity', 1 - distance * .78);
    ticks.append(tick);
  }
  input.before(ruler);
  ruler.append(ticks, value, input);

  function refresh() {
    const min = Number(input.min), max = Number(input.max);
    const proportion = max > min ? (input.valueAsNumber - min) / (max - min) : .5;
    ruler.style.setProperty('--position', proportion * 100 + '%');
    const numericValue = input.id === 'size' ? Number(input.value) + 1 : input.value;
    value.textContent = input.disabled ? '—' : numericValue + (input.dataset.unit ?? (input.id === 'photo-scale' ? '%' : ''));
  }

  input.addEventListener('input', refresh);
  if (output) new MutationObserver(refresh).observe(output, {childList: true, characterData: true, subtree: true});
  refresh();
}

mountRuler(circleSize, byId('circle-value'));
mountRuler(photoScaleInput, byId('scale-value'));
mountRuler(size, byId('size-label'));
mountRuler(removedCount, byId('removed-value'));
mountRuler(shownCount, byId('shown-value'));

new ResizeObserver(fit).observe(stage);
loadImage('demo.jpg', 'Демонстрационное фото');
