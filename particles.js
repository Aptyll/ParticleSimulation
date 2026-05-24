// WebGL Particle Simulation - Memory Optimized for 1M Particles
class ParticleSystem {
    constructor(canvas) {
        this.canvas = canvas;
        this.gl = canvas.getContext('webgl2');
        
        if (!this.gl) {
            alert('WebGL 2.0 not supported');
            return;
        }

        this.spawnRatePerSecond = 1000; // Particles per second (user controllable)
        this.lastSpawnTime = performance.now();
        this.spawnTimeAccumulator = 0; // Accumulator for consistent spawn timing
        this.particlesToSpawn = 0; // Accumulated particles to spawn
        this.isPaused = false; // Animation pause state
        this.animationFrameId = null; // Track animation frame
        this.roundRobinIndex = 0; // Persistent index for round-robin particle distribution across frames
        this.spawnMode = 'fountain'; // Particle spawn mode: 'fountain', 'wind', or 'rain'
        
        this.colorCounts = {}; // Object mapping color strings to target counts
        this.cachedColorCounts = {}; // Cached actual particle counts per color (updated incrementally)
        this.availableColors = []; // Store color definitions
        
        // Memory-optimized particle storage: Reduced from 17 to 12 bytes per particle
        // Each particle: [x, y] = 2 floats (8 bytes) + [vx, vy] = 2 Int16 (4 bytes) + colorIndex (1 byte) = 13 bytes
        // Actually: Using packed format - positions as Float32, velocities as Int16 scaled
        this.particleData = null; // Float32Array for positions (x, y) - 2 floats per particle
        this.velocityData = null; // Int16Array for velocities (vx, vy) - 2 int16s per particle (scaled by 1000)
        this.colorIndexData = null; // Uint8Array for color indices - 1 byte per particle
        this.particleCount = 0;
        this.maxParticles = 1000000; // Support up to 1M particles
        this.particleCapacity = 0;
        
        // Velocity scaling factor (Int16 range: -32768 to 32767)
        // Scale velocities by 1000: actual velocity = velocityInt16 / 1000
        this.velocityScale = 1000.0;
        this.velocityScaleInv = 1.0 / 1000.0; // Pre-compute inverse for faster division
        
        // Performance tracking
        this.frameCount = 0;
        this.lastFpsUpdate = performance.now();
        this.fps = 0;
        
        // Real-time particle speed tracking (for lag detection)
        this.referenceParticleIndex = 0; // Track a reference particle
        this.lastRealTimeCheck = performance.now();
        this.referenceParticleLastX = 0;
        this.referenceParticleLastY = 0;
        this.referenceParticleVelocity = 0; // Store velocity magnitude
        this.simulationSpeed = 1.0; // 1.0 = normal speed, <1.0 = lagging
        this.frameCountForSpeedTracking = 0; // Track frames between real-time checks

        this.worldWidth = 3840;
        this.worldHeight = 2160;

        this.cameraX = this.worldWidth * 0.5;
        this.cameraY = this.worldHeight * 0.5;
        this.idlePixelsPerWorld = 1;
        this.zoomMultiplier = 1;

        this.pointerCanvasBackingX = 0;
        this.pointerCanvasBackingY = 0;
        this.pointerOverCanvas = false;
        this.settingsOpen = false;

        this.middlePanDragging = false;
        this.middlePanPointerId = null;
        this.middlePanLastBX = 0;
        this.middlePanLastBY = 0;

        this.marqueeSelecting = false;
        this.marqueePointerId = null;
        this.marqueeStartBX = 0;
        this.marqueeStartBY = 0;
        this.marqueeCurrentBX = 0;
        this.marqueeCurrentBY = 0;
        this.selectionFrozenWorld = null;

        /**
         * Edge-handle resize (HTML overlay). Only one edge moves per drag.
         * - 'top' / 'left' edges are clamped at world 0 (cannot push origin negative).
         * - 'right' moves worldWidth; 'bottom' moves worldHeight.
         * No particle translation, no camera shift — particles are clamped via
         * `clampParticlesToBounds()` after resize.
         */
        this.boundaryEdgeDragging = false;
        this.boundaryEdgeDragPointerId = null;
        this.boundaryEdgeDragName = null;

        /** 'toroidal' wrap | 'reflect' elastic bounce at box walls */
        this.boundaryMode = 'toroidal';

        this.edgePanMarginPx = 64;
        this.edgePanMaxSpeed = 800;
        this.zoomWheelSensitivity = 0.001;
        this.zoomMinRel = 0.02;
        this.zoomMaxRel = 480;

        this.particlePixelSize = 1;
        this.particleSpeedMul = 1;

        this.prevRenderWallClock = performance.now();

        this.init();
    }

    init() {
        this.resize();
        window.addEventListener('resize', () => this.resize());
        
        this.createShaders();
        this.createBuffers();
        this.setupColorPalette();
        this.createParticles();
        this.setupSlider();
        this.setupSimulationSliders();
        this.setupControls();
        this.setupCameraInput();
        this.setupParticleSelection();
        this.setupSettingsOverlay();
        this.createBoundaryResources();
        this.setupBoundaryEdgeHandles();

        this.animate();
    }

    setupSlider() {
        // Spawn rate toggle button - cycles through 1K, 10K, 100K
        const spawnRateToggle = document.getElementById('spawnRateToggle');
        
        // Define spawn rates in order (cycling order)
        this.spawnRates = [
            { value: 1000, label: '1K' },
            { value: 10000, label: '10K' },
            { value: 100000, label: '100K' }
        ];
        
        // Track current rate index
        this.currentSpawnRateIndex = 0;

        if (spawnRateToggle) {
            // Update button text and spawn rate based on current index
            this.updateSpawnRateButton();
            
            spawnRateToggle.addEventListener('click', () => {
                // Cycle to next rate
                this.currentSpawnRateIndex = (this.currentSpawnRateIndex + 1) % this.spawnRates.length;
                
                // Update spawn rate
                const newRate = this.spawnRates[this.currentSpawnRateIndex];
                this.spawnRatePerSecond = newRate.value;
                
                // Update button text
                this.updateSpawnRateButton();
                
                // Reset accumulator and round-robin index when spawn rate changes for consistent timing
                this.spawnTimeAccumulator = 0;
                this.roundRobinIndex = 0;
            });
        }
    }

    setupSimulationSliders() {
        const sizeSlider = document.getElementById('particleSizeSlider');
        const sizeValue = document.getElementById('particleSizeValue');
        const speedSlider = document.getElementById('particleSpeedSlider');
        const speedValue = document.getElementById('particleSpeedValue');

        const syncSize = () => {
            let v = Number(sizeSlider?.value);
            if (!Number.isFinite(v)) {
                v = 1;
            }
            v = Math.max(1, Math.min(24, Math.round(v)));
            this.particlePixelSize = v;
            if (sizeSlider) {
                sizeSlider.value = String(v);
            }
            if (sizeValue) {
                sizeValue.textContent = String(v);
            }
        };

        const syncSpeed = () => {
            let pct = Number(speedSlider?.value);
            if (!Number.isFinite(pct)) {
                pct = 100;
            }
            pct = Math.max(0, Math.min(1000, pct));
            this.particleSpeedMul = pct / 100;
            if (speedSlider) {
                speedSlider.value = String(pct);
            }
            if (speedValue) {
                speedValue.textContent = `${Math.round(pct)}%`;
            }
        };

        if (sizeSlider) {
            syncSize();
            sizeSlider.addEventListener('input', syncSize);
        }
        if (speedSlider) {
            syncSpeed();
            speedSlider.addEventListener('input', syncSpeed);
        }
    }

    updateSpawnRateButton() {
        const spawnRateToggle = document.getElementById('spawnRateToggle');
        if (spawnRateToggle && this.spawnRates) {
            const currentRate = this.spawnRates[this.currentSpawnRateIndex];
            spawnRateToggle.textContent = currentRate.label;
        }
    }
    
    colorToKey(color) {
        return `${color[0]},${color[1]},${color[2]}`;
    }
    
    getParticleCountForColor(color) {
        // Use cached count for O(1) lookup instead of scanning all particles
        const colorKey = this.colorToKey(color);
        return this.cachedColorCounts[colorKey] || 0;
    }
    
    getColorIndex(color) {
        // Find color index in availableColors array
        for (let i = 0; i < this.availableColors.length; i++) {
            const c = this.availableColors[i].rgb;
            if (c[0] === color[0] && c[1] === color[1] && c[2] === color[2]) {
                return i;
            }
        }
        return 0; // Default to first color
    }
    
    ensureParticleCapacity(count) {
        if (count > this.particleCapacity) {
            // Grow capacity by 1.5x or to target count, whichever is larger
            const newCapacity = Math.max(
                Math.ceil(this.particleCapacity * 1.5),
                count
            );
            
            // Optimized: positions (2 floats) + velocities (2 int16s) + color (1 byte)
            const newParticleData = new Float32Array(newCapacity * 2); // x, y only
            const newVelocityData = new Int16Array(newCapacity * 2); // vx, vy scaled
            const newColorIndexData = new Uint8Array(newCapacity);
            
            // Copy existing data
            if (this.particleData) {
                newParticleData.set(this.particleData.subarray(0, this.particleCount * 2));
            }
            if (this.velocityData) {
                newVelocityData.set(this.velocityData.subarray(0, this.particleCount * 2));
            }
            if (this.colorIndexData) {
                newColorIndexData.set(this.colorIndexData.subarray(0, this.particleCount));
            }
            
            this.particleData = newParticleData;
            this.velocityData = newVelocityData;
            this.colorIndexData = newColorIndexData;
            this.particleCapacity = newCapacity;
        }
    }
    
    /**
     * Calculate accurate memory usage for particles
     * Returns an object with detailed memory breakdown
     * 
     * Memory breakdown (OPTIMIZED):
     * - Particle Storage: TypedArrays storing particle data
     *   - Float32Array: capacity * 2 floats * 4 bytes = 8 bytes per particle capacity (positions)
     *   - Int16Array: capacity * 2 int16s * 2 bytes = 4 bytes per particle capacity (velocities)
     *   - Uint8Array: capacity * 1 byte per particle capacity (color indices)
     *   - Total: 13 bytes per particle (reduced from 17 bytes)
     * - Rendering Buffers: Temporary buffers used each frame for WebGL
     *   - Position buffer: particleCount * 2 floats * 4 bytes
     *   - Color index buffer: particleCount * 1 float * 4 bytes (replaces old color buffer)
     *   - Size: Uniform (constant, no per-particle storage)
     *   - Color palette: Uniform array (10 colors, ~120 bytes total, not per-particle)
     * - WebGL Buffer Overhead: Metadata for GPU buffers (~64 bytes per buffer)
     */
    calculateMemoryUsage() {
        const result = {
            particleStorage: {
                allocated: 0,
                used: 0,
                overhead: 0
            },
            renderingBuffers: {
                allocated: 0,
                used: 0
            },
            total: {
                allocated: 0,
                used: 0,
                bytesPerParticle: 0
            }
        };
        
        // Particle storage memory (Optimized TypedArrays)
        if (this.particleData && this.velocityData && this.colorIndexData) {
            // Allocated capacity
            // Float32Array: capacity * 2 floats * 4 bytes = capacity * 8 bytes (positions)
            // Int16Array: capacity * 2 int16s * 2 bytes = capacity * 4 bytes (velocities)
            // Uint8Array: capacity * 1 byte (color indices)
            const particleDataBytes = this.particleCapacity * 2 * 4; // Float32Array for positions
            const velocityDataBytes = this.particleCapacity * 2 * 2; // Int16Array for velocities
            const colorIndexBytes = this.particleCapacity * 1; // Uint8Array
            
            result.particleStorage.allocated = particleDataBytes + velocityDataBytes + colorIndexBytes;
            
            // Actually used memory
            const usedParticleDataBytes = this.particleCount * 2 * 4; // Float32Array
            const usedVelocityDataBytes = this.particleCount * 2 * 2; // Int16Array
            const usedColorIndexBytes = this.particleCount * 1; // Uint8Array
            
            result.particleStorage.used = usedParticleDataBytes + usedVelocityDataBytes + usedColorIndexBytes;
            result.particleStorage.overhead = result.particleStorage.allocated - result.particleStorage.used;
        }
        
        // Rendering buffer memory (temporary buffers used each frame)
        if (this.positionBufferData && this.colorIndexBufferData) {
            const currentCount = this.particleCount;
            
            // Position buffer: currentCount * 2 floats * 4 bytes
            const positionBufferBytes = this.positionBufferData.length * 4;
            
            // Color index buffer: currentCount * 1 float * 4 bytes (replaces color buffer)
            const colorIndexBufferBytes = this.colorIndexBufferData.length * 4;
            
            // Size is now a uniform (no buffer needed)
            // Color palette is now a uniform (no buffer needed)
            
            result.renderingBuffers.allocated = positionBufferBytes + colorIndexBufferBytes;
            result.renderingBuffers.used = result.renderingBuffers.allocated; // These are always fully used
        }
        
        // WebGL buffer overhead (estimated - GPU-side buffers also have some CPU overhead)
        // This is minimal but exists for buffer metadata
        const webglBufferOverhead = 2 * 64; // ~64 bytes per WebGL buffer handle/metadata (2 buffers: position + colorIndex)
        
        // Total memory
        result.total.allocated = result.particleStorage.allocated + result.renderingBuffers.allocated + webglBufferOverhead;
        result.total.used = result.particleStorage.used + result.renderingBuffers.allocated + webglBufferOverhead;
        
        // Calculate bytes per particle (only for used particles)
        if (this.particleCount > 0) {
            result.total.bytesPerParticle = result.total.used / this.particleCount;
        } else {
            result.total.bytesPerParticle = 0;
        }
        
        return result;
    }

    setupColorPalette() {
        const colorSliderList = document.getElementById('colorSliderList');

        // Define available colors (RGB values 0-1)
        this.availableColors = [
            { name: 'Blue', rgb: [0.4, 0.7, 1.0] },
            { name: 'Purple', rgb: [0.6, 0.4, 0.9] },
            { name: 'Pink', rgb: [0.9, 0.4, 0.6] },
            { name: 'Yellow', rgb: [1.0, 0.9, 0.3] },
            { name: 'Red', rgb: [1.0, 0.3, 0.3] },
            { name: 'White', rgb: [0.9, 0.9, 0.9] }
        ];

        // Initialize color counts
        this.availableColors.forEach(colorData => {
            const colorKey = this.colorToKey(colorData.rgb);
            this.colorCounts[colorKey] = 0;
            this.cachedColorCounts[colorKey] = 0; // Initialize cached counts
        });

        // Pre-compute color arrays as Float32Arrays for faster render loop access
        this.precomputedColors = [];
        this.availableColors.forEach(colorData => {
            this.precomputedColors.push(new Float32Array(colorData.rgb));
        });

        // Pre-compute color palette array for uniform upload (flattened: [r,g,b, r,g,b, ...])
        this.colorPaletteArray = new Float32Array(this.availableColors.length * 3);
        for (let i = 0; i < this.availableColors.length; i++) {
            const rgb = this.availableColors[i].rgb;
            const idx = i * 3;
            this.colorPaletteArray[idx] = rgb[0];
            this.colorPaletteArray[idx + 1] = rgb[1];
            this.colorPaletteArray[idx + 2] = rgb[2];
        }

        // Create individual sliders for each color
        this.colorToSliderIndex = {}; // Map color keys to slider indices
        this.availableColors.forEach((colorData, index) => {
            const colorKey = this.colorToKey(colorData.rgb);
            this.colorToSliderIndex[colorKey] = index;
            const sliderItem = document.createElement('div');
            sliderItem.className = 'color-slider-item';

            const slider = document.createElement('input');
            slider.type = 'range';
            slider.id = `colorSlider-${index}`;
            slider.min = '0';
            slider.max = '500000';
            slider.value = '0';
            slider.step = '1000';

            // Set the slider knob color to match the particle color
            const rgbColor = `rgb(${Math.round(colorData.rgb[0] * 255)}, ${Math.round(colorData.rgb[1] * 255)}, ${Math.round(colorData.rgb[2] * 255)})`;
            slider.style.setProperty('--thumb-color', rgbColor);

            // Current count display (left side)
            const currentCountDisplay = document.createElement('span');
            currentCountDisplay.className = 'current-count';
            currentCountDisplay.id = `colorCurrentCount-${index}`;
            currentCountDisplay.textContent = '0';

            // Target count display (right side)
            const targetCountDisplay = document.createElement('span');
            targetCountDisplay.className = 'target-count';
            targetCountDisplay.id = `colorTargetCount-${index}`;
            targetCountDisplay.textContent = '0';

            // MAX button to set slider to maximum value
            const maxButton = document.createElement('button');
            maxButton.className = 'max-button';
            maxButton.textContent = 'MAX';
            maxButton.type = 'button';
            maxButton.addEventListener('click', () => {
                const maxValue = parseInt(slider.max);
                slider.value = maxValue;
                // Trigger the input event to update everything
                slider.dispatchEvent(new Event('input'));
            });

            // Handle slider changes - set target count and delete particles if needed
            slider.addEventListener('input', (e) => {
                const targetCount = parseInt(e.target.value);
                const colorKey = this.colorToKey(colorData.rgb);
                const currentCount = this.cachedColorCounts[colorKey] || 0;

                // Set target count for this color
                this.colorCounts[colorKey] = targetCount;
                
                // Update target count display (right side)
                targetCountDisplay.textContent = targetCount.toLocaleString();
                
                // If target is less than current count, delete excess particles
                if (targetCount < currentCount) {
                    const particlesToDelete = currentCount - targetCount;
                    this.deleteParticles(colorData.rgb, particlesToDelete);
                }
            });

            // Append in order: current count, slider, target count, MAX button
            sliderItem.appendChild(currentCountDisplay);
            sliderItem.appendChild(slider);
            sliderItem.appendChild(targetCountDisplay);
            sliderItem.appendChild(maxButton);
            colorSliderList.appendChild(sliderItem);
        });
    }


    resize() {
        const dpr = window.devicePixelRatio || 1;
        const rect = this.canvas.getBoundingClientRect();

        this.canvas.width = rect.width * dpr;
        this.canvas.height = rect.height * dpr;

        this.gl.viewport(0, 0, this.canvas.width, this.canvas.height);

        this.width = this.canvas.width;
        this.height = this.canvas.height;

        this.refreshIdlePixelsPerWorld();
    }

    refreshIdlePixelsPerWorld() {
        this.idlePixelsPerWorld = Math.min(
            this.width / Math.max(this.worldWidth, 1e-6),
            this.height / Math.max(this.worldHeight, 1e-6)
        );
    }

    getEffectivePixelsPerWorld() {
        return this.idlePixelsPerWorld * this.zoomMultiplier;
    }

    clampZoomMultiplier() {
        if (this.zoomMinRel >= this.zoomMaxRel) {
            this.zoomMaxRel = this.zoomMinRel + 0.05;
        }
        this.zoomMultiplier = Math.max(this.zoomMinRel, Math.min(this.zoomMaxRel, this.zoomMultiplier));
    }

    resetCameraFitWorld() {
        this.refreshIdlePixelsPerWorld();
        if (this.idlePixelsPerWorld <= 0) {
            return;
        }
        this.zoomMultiplier = 1;
        this.cameraX = this.worldWidth * 0.5;
        this.cameraY = this.worldHeight * 0.5;
        this.clampZoomMultiplier();
    }

    backingPixelFromClientEvent(ev) {
        const rect = this.canvas.getBoundingClientRect();
        const scaleX = this.width / Math.max(rect.width, 1e-6);
        const scaleY = this.height / Math.max(rect.height, 1e-6);
        const bx = (ev.clientX - rect.left) * scaleX;
        const by = (ev.clientY - rect.top) * scaleY;
        return { bx, by };
    }

    worldFromBackingPixel(px, py) {
        const p = this.getEffectivePixelsPerWorld();
        const inv = p > 0 ? 1 / p : 0;
        return {
            wx: this.cameraX + (px - this.width * 0.5) * inv,
            wy: this.cameraY - (py - this.height * 0.5) * inv
        };
    }

    backingPixelFromWorld(wx, wy) {
        const ppw = this.getEffectivePixelsPerWorld();
        const cw = this.width;
        const ch = this.height;
        const bx = cw * 0.5 + (wx - this.cameraX) * ppw;
        const by = ch * 0.5 - (wy - this.cameraY) * ppw;
        return { bx, by };
    }

    syncBoundaryGeometry() {
        const gl = this.gl;
        if (!gl || !this.boundaryBuffer || !this.boundaryWorldVerts) {
            return;
        }
        const W = this.worldWidth;
        const H = this.worldHeight;
        const v = this.boundaryWorldVerts;
        v[2] = W;
        v[3] = 0;
        v[4] = W;
        v[5] = H;
        v[6] = 0;
        v[7] = H;
        v[8] = 0;
        v[9] = 0;
        gl.bindBuffer(gl.ARRAY_BUFFER, this.boundaryBuffer);
        gl.bufferSubData(gl.ARRAY_BUFFER, 0, v);
    }

    /**
     * Set `worldWidth` from a right-edge drag (cursor world X). Left edge stays at 0.
     * Allowed range: [minW, maxW].
     */
    setWorldWidthFromRightEdge(cursorWx) {
        const minW = 480;
        const maxW = 65536;
        const nw = Math.max(minW, Math.min(maxW, Math.round(cursorWx)));
        if (nw === this.worldWidth) return;
        this.worldWidth = nw;
        this.clampParticlesToBounds();
        this.syncBoundaryGeometry();
    }

    /**
     * Set `worldHeight` from a bottom-edge drag (cursor world Y). Top edge stays at 0.
     * Allowed range: [minH, maxH].
     */
    setWorldHeightFromBottomEdge(cursorWy) {
        const minH = 270;
        const maxH = 65536;
        const nh = Math.max(minH, Math.min(maxH, Math.round(cursorWy)));
        if (nh === this.worldHeight) return;
        this.worldHeight = nh;
        this.clampParticlesToBounds();
        this.syncBoundaryGeometry();
    }

    /**
     * Top edge — pinned at world Y=0 (cannot push above). Dragging it down shrinks
     * the world by reducing `worldHeight`; we treat cursor Y as the distance from
     * the new top (which stays 0) to the bottom, so effectively
     *   newHeight = worldHeight - cursorWy.
     */
    setWorldFromTopEdge(cursorWy) {
        const minH = 270;
        const maxH = 65536;
        const proposed = this.worldHeight - cursorWy;
        const nh = Math.max(minH, Math.min(maxH, Math.round(proposed)));
        if (nh === this.worldHeight) return;
        this.worldHeight = nh;
        this.clampParticlesToBounds();
        this.syncBoundaryGeometry();
    }

    /**
     * Left edge — pinned at world X=0; dragging right shrinks the world.
     *   newWidth = worldWidth - cursorWx.
     */
    setWorldFromLeftEdge(cursorWx) {
        const minW = 480;
        const maxW = 65536;
        const proposed = this.worldWidth - cursorWx;
        const nw = Math.max(minW, Math.min(maxW, Math.round(proposed)));
        if (nw === this.worldWidth) return;
        this.worldWidth = nw;
        this.clampParticlesToBounds();
        this.syncBoundaryGeometry();
    }

    clampParticlesToBounds() {
        const w = this.worldWidth;
        const h = this.worldHeight;
        const n = this.particleCount;
        if (n <= 0 || !this.particleData || !this.velocityData) {
            return;
        }
        const pd = this.particleData;
        const vd = this.velocityData;
        const eps = 1e-4;

        if (this.boundaryMode === 'toroidal') {
            for (let i = 0; i < n; i++) {
                const j = i * 2;
                let x = pd[j];
                let y = pd[j + 1];
                if (x < 0 || x >= w || y < 0 || y >= h) {
                    while (x < 0) x += w;
                    while (x >= w) x -= w;
                    while (y < 0) y += h;
                    while (y >= h) y -= h;
                    pd[j] = x;
                    pd[j + 1] = y;
                }
            }
        } else {
            for (let i = 0; i < n; i++) {
                const j = i * 2;
                const k = i * 2;
                let x = pd[j];
                let y = pd[j + 1];
                let vx = vd[k];
                let vy = vd[k + 1];
                if (x <= eps) {
                    x = eps;
                    vx = Math.max(-32768, Math.min(32767, -vx));
                } else if (x >= w - eps) {
                    x = Math.max(eps, w - eps);
                    vx = Math.max(-32768, Math.min(32767, -vx));
                }
                if (y <= eps) {
                    y = eps;
                    vy = Math.max(-32768, Math.min(32767, -vy));
                } else if (y >= h - eps) {
                    y = Math.max(eps, h - eps);
                    vy = Math.max(-32768, Math.min(32767, -vy));
                }
                vd[k] = vx;
                vd[k + 1] = vy;
                pd[j] = x;
                pd[j + 1] = y;
            }
        }
    }

    /**
     * Place the four DOM edge handles centered on each side of the world rect.
     * Uses CSS-pixel math throughout (matches getBoundingClientRect, sidesteps DPR).
     */
    syncBoundaryEdgeHandlesOverlay() {
        const root = document.getElementById('boundaryEdgeHandles');
        if (!root || this.settingsOpen) {
            if (root) {
                root.style.visibility = 'hidden';
            }
            return;
        }
        root.style.visibility = 'visible';

        const rect = this.canvas.getBoundingClientRect();
        const cssWidth = Math.max(rect.width, 1e-6);
        const cssHeight = Math.max(rect.height, 1e-6);
        const ppwBacking = this.getEffectivePixelsPerWorld();
        if (ppwBacking <= 0) {
            return;
        }
        const ppwCssX = (ppwBacking * cssWidth) / Math.max(this.width, 1);
        const ppwCssY = (ppwBacking * cssHeight) / Math.max(this.height, 1);

        const worldToCss = (wx, wy) => ({
            x: rect.left + cssWidth * 0.5 + (wx - this.cameraX) * ppwCssX,
            y: rect.top + cssHeight * 0.5 - (wy - this.cameraY) * ppwCssY
        });

        const W = this.worldWidth;
        const H = this.worldHeight;
        const midX = W * 0.5;
        const midY = H * 0.5;

        const targets = {
            top: worldToCss(midX, 0),
            bottom: worldToCss(midX, H),
            left: worldToCss(0, midY),
            right: worldToCss(W, midY)
        };

        const sizes = {
            top: { w: 28, h: 10 },
            bottom: { w: 28, h: 10 },
            left: { w: 10, h: 28 },
            right: { w: 10, h: 28 }
        };

        root.querySelectorAll('.boundary-edge-handle').forEach(el => {
            const name = el.dataset.edge;
            const t = targets[name];
            const s = sizes[name];
            if (!t || !s) return;
            el.style.transform =
                `translate(${t.x - s.w * 0.5}px, ${t.y - s.h * 0.5}px)`;
        });

        const labels = {
            top: String(this.worldHeight),
            bottom: String(this.worldHeight),
            left: String(this.worldWidth),
            right: String(this.worldWidth)
        };

        const labelGap = 6;
        root.querySelectorAll('.boundary-edge-label').forEach(el => {
            const name = el.dataset.edgeLabel;
            const t = targets[name];
            const s = sizes[name];
            if (!t || !s) return;
            const text = labels[name];
            if (el.textContent !== text) {
                el.textContent = text;
            }
            const lw = el.offsetWidth || 0;
            const lh = el.offsetHeight || 0;
            let lx;
            let ly;
            if (name === 'top') {
                lx = t.x - lw * 0.5;
                ly = t.y - s.h * 0.5 - lh - labelGap;
            } else if (name === 'bottom') {
                lx = t.x - lw * 0.5;
                ly = t.y + s.h * 0.5 + labelGap;
            } else if (name === 'left') {
                lx = t.x - s.w * 0.5 - lw - labelGap;
                ly = t.y - lh * 0.5;
            } else {
                lx = t.x + s.w * 0.5 + labelGap;
                ly = t.y - lh * 0.5;
            }
            el.style.transform = `translate(${lx}px, ${ly}px)`;
        });
    }

    setupBoundaryEdgeHandles() {
        const root = document.getElementById('boundaryEdgeHandles');
        if (!root) {
            return;
        }

        root.querySelectorAll('.boundary-edge-handle').forEach(el => {
            const name = el.dataset.edge;
            if (!name) return;

            const applyForEdge = (wx, wy) => {
                if (name === 'right') this.setWorldWidthFromRightEdge(wx);
                else if (name === 'bottom') this.setWorldHeightFromBottomEdge(wy);
                else if (name === 'top') this.setWorldFromTopEdge(wy);
                else if (name === 'left') this.setWorldFromLeftEdge(wx);
            };

            el.addEventListener('pointerdown', ev => {
                ev.preventDefault();
                ev.stopPropagation();
                if (this.settingsOpen) return;

                this.boundaryEdgeDragging = true;
                this.boundaryEdgeDragPointerId = ev.pointerId;
                this.boundaryEdgeDragName = name;
                try {
                    el.setPointerCapture(ev.pointerId);
                } catch (_) {
                    /* noop */
                }
            });

            el.addEventListener('pointermove', ev => {
                if (
                    !this.boundaryEdgeDragging ||
                    ev.pointerId !== this.boundaryEdgeDragPointerId ||
                    el.dataset.edge !== this.boundaryEdgeDragName
                ) {
                    return;
                }
                const { bx, by } = this.backingPixelFromClientEvent(ev);
                const { wx, wy } = this.worldFromBackingPixel(bx, by);
                applyForEdge(wx, wy);
            });

            const endDrag = ev => {
                if (
                    !this.boundaryEdgeDragging ||
                    ev.pointerId !== this.boundaryEdgeDragPointerId
                ) {
                    return;
                }
                try {
                    el.releasePointerCapture(ev.pointerId);
                } catch (_) {
                    /* noop */
                }
                this.boundaryEdgeDragging = false;
                this.boundaryEdgeDragPointerId = null;
                this.boundaryEdgeDragName = null;
            };

            el.addEventListener('pointerup', endDrag);
            el.addEventListener('pointercancel', endDrag);
            el.addEventListener('lostpointercapture', ev => {
                if (ev.pointerId === this.boundaryEdgeDragPointerId) {
                    this.boundaryEdgeDragging = false;
                    this.boundaryEdgeDragPointerId = null;
                    this.boundaryEdgeDragName = null;
                }
            });
        });
    }

    worldRectFromBackingRect(sbX, sbY, cbX, cbY) {
        const sx0 = Math.min(sbX, cbX);
        const sx1 = Math.max(sbX, cbX);
        const sy0 = Math.min(sbY, cbY);
        const sy1 = Math.max(sbY, cbY);
        const cw = this.width;
        const ch = this.height;
        const ppw = this.getEffectivePixelsPerWorld();
        if (ppw <= 0 || cw <= 0 || ch <= 0) {
            return null;
        }
        const wx0 = this.cameraX + (sx0 - cw * 0.5) / ppw;
        const wx1 = this.cameraX + (sx1 - cw * 0.5) / ppw;
        const wyA = this.cameraY - (sy0 - ch * 0.5) / ppw;
        const wyB = this.cameraY - (sy1 - ch * 0.5) / ppw;
        return {
            xmin: Math.min(wx0, wx1),
            xmax: Math.max(wx0, wx1),
            ymin: Math.min(wyA, wyB),
            ymax: Math.max(wyA, wyB)
        };
    }

    getActiveParticleSelectionWorldRect() {
        if (this.marqueeSelecting) {
            return this.worldRectFromBackingRect(
                this.marqueeStartBX,
                this.marqueeStartBY,
                this.marqueeCurrentBX,
                this.marqueeCurrentBY
            );
        }
        return this.selectionFrozenWorld;
    }

    countParticlesInWorldRect(rect) {
        if (!rect || !this.particleData || this.particleCount <= 0) {
            return 0;
        }
        const pd = this.particleData;
        const { xmin, xmax, ymin, ymax } = rect;
        let c = 0;
        const n = this.particleCount;
        for (let i = 0; i < n; i++) {
            const j = i * 2;
            const x = pd[j];
            const y = pd[j + 1];
            if (x >= xmin && x <= xmax && y >= ymin && y <= ymax) {
                c++;
            }
        }
        return c;
    }

    worldRectToClientCssBounds(rect) {
        if (!rect) {
            return null;
        }
        const cw = this.width;
        const ch = this.height;
        const ppw = this.getEffectivePixelsPerWorld();
        if (ppw <= 0 || cw <= 0 || ch <= 0) {
            return null;
        }
        const cr = this.canvas.getBoundingClientRect();
        const corners = [
            [rect.xmin, rect.ymin],
            [rect.xmax, rect.ymin],
            [rect.xmax, rect.ymax],
            [rect.xmin, rect.ymax]
        ];
        let minX = Infinity;
        let minY = Infinity;
        let maxX = -Infinity;
        let maxY = -Infinity;
        for (let k = 0; k < corners.length; k++) {
            const wx = corners[k][0];
            const wy = corners[k][1];
            const bx = cw * 0.5 + (wx - this.cameraX) * ppw;
            const by = ch * 0.5 - (wy - this.cameraY) * ppw;
            const vx = cr.left + (bx / cw) * cr.width;
            const vy = cr.top + (by / ch) * cr.height;
            if (vx < minX) minX = vx;
            if (vx > maxX) maxX = vx;
            if (vy < minY) minY = vy;
            if (vy > maxY) maxY = vy;
        }
        const wCss = Math.max(1, maxX - minX);
        const hCss = Math.max(1, maxY - minY);
        return { left: minX, top: minY, width: wCss, height: hCss };
    }

    clearParticleSelection() {
        this.marqueeSelecting = false;
        this.marqueePointerId = null;
        this.selectionFrozenWorld = null;
        this.updateParticleSelectionHud();
    }

    updateParticleSelectionHud() {
        const hud = document.getElementById('particleSelectionHud');
        const label = document.getElementById('particleSelectionCountLabel');
        const showing = !!(this.marqueeSelecting || this.selectionFrozenWorld !== null);

        if (!hud || !label) {
            return;
        }

        if (!showing) {
            hud.classList.remove('is-visible');
            hud.style.width = '';
            hud.style.height = '';
            hud.style.left = '';
            hud.style.top = '';
            label.textContent = '0 selected';
            return;
        }

        const worldRect = this.getActiveParticleSelectionWorldRect();
        if (!worldRect) {
            hud.classList.remove('is-visible');
            label.textContent = '0 selected';
            return;
        }

        const n = this.countParticlesInWorldRect(worldRect);
        label.textContent = `${n.toLocaleString()} selected`;

        const b = this.worldRectToClientCssBounds(worldRect);
        if (!b) {
            hud.classList.remove('is-visible');
            return;
        }

        hud.classList.add('is-visible');
        hud.style.left = `${b.left}px`;
        hud.style.top = `${b.top}px`;
        hud.style.width = `${b.width}px`;
        hud.style.height = `${b.height}px`;
    }

    finalizeMarqueeSelection(ev) {
        if (!this.marqueeSelecting || ev.pointerId !== this.marqueePointerId) {
            return;
        }

        const MARQUEE_MIN_BACKING = 6;
        const dx = Math.abs(this.marqueeCurrentBX - this.marqueeStartBX);
        const dy = Math.abs(this.marqueeCurrentBY - this.marqueeStartBY);

        let nextFrozen = null;
        if (Math.max(dx, dy) >= MARQUEE_MIN_BACKING) {
            const cand = this.worldRectFromBackingRect(
                this.marqueeStartBX,
                this.marqueeStartBY,
                this.marqueeCurrentBX,
                this.marqueeCurrentBY
            );
            const tiny =
                cand &&
                (cand.xmax - cand.xmin <= 1e-6 || cand.ymax - cand.ymin <= 1e-6);
            nextFrozen = tiny ? null : cand;
        }

        try {
            this.canvas.releasePointerCapture(ev.pointerId);
        } catch (_) {
            /* noop */
        }

        this.marqueeSelecting = false;
        this.marqueePointerId = null;
        this.selectionFrozenWorld = nextFrozen;
        this.updateParticleSelectionHud();
    }

    abandonMarqueeSelection(ev) {
        if (!this.marqueeSelecting || ev.pointerId !== this.marqueePointerId) {
            return;
        }

        try {
            this.canvas.releasePointerCapture(ev.pointerId);
        } catch (_) {
            /* noop */
        }

        this.marqueeSelecting = false;
        this.marqueePointerId = null;
        this.selectionFrozenWorld = null;
        this.updateParticleSelectionHud();
    }

    setupParticleSelection() {
        const canvas = this.canvas;
        const hud = document.getElementById('particleSelectionHud');
        const btn = document.getElementById('particleSelectionClearBtn');

        const onClear = ev => {
            ev.preventDefault();
            ev.stopPropagation();
            this.clearParticleSelection();
        };

        if (btn) {
            btn.addEventListener('click', onClear);
        }

        if (hud) {
            hud.addEventListener(
                'pointerdown',
                ev => ev.stopPropagation()
            );
        }

        canvas.addEventListener(
            'pointerdown',
            ev => {
                if (ev.button !== 0) {
                    return;
                }
                if (this.settingsOpen || this.middlePanDragging) {
                    return;
                }
                ev.preventDefault();
                const { bx, by } = this.backingPixelFromClientEvent(ev);

                this.selectionFrozenWorld = null;
                this.marqueeSelecting = true;
                this.marqueePointerId = ev.pointerId;
                this.marqueeStartBX = bx;
                this.marqueeStartBY = by;
                this.marqueeCurrentBX = bx;
                this.marqueeCurrentBY = by;
                try {
                    canvas.setPointerCapture(ev.pointerId);
                } catch (_) {
                    /* noop */
                }
                this.updateParticleSelectionHud();
            }
        );

        canvas.addEventListener('pointerup', ev => {
            if (ev.button !== 0) {
                return;
            }
            this.finalizeMarqueeSelection(ev);
        });

        canvas.addEventListener('pointercancel', ev => this.abandonMarqueeSelection(ev));
    }

    zoomTowardBackingPixel(px, py, wheelFactor) {
        const effOld = this.getEffectivePixelsPerWorld();
        if (effOld <= 0) return;

        const { wx, wy } = this.worldFromBackingPixel(px, py);

        this.zoomMultiplier *= wheelFactor;
        this.clampZoomMultiplier();

        const effNew = this.getEffectivePixelsPerWorld();
        if (effNew <= 0) return;

        const invNew = 1 / effNew;
        this.cameraX = wx - (px - this.width * 0.5) * invNew;
        this.cameraY = wy + (py - this.height * 0.5) * invNew;
    }

    updateCamera(dtSeconds) {
        if (!this.pointerOverCanvas || this.settingsOpen || this.middlePanDragging || this.marqueeSelecting || this.boundaryEdgeDragging) {
            return;
        }

        const w = this.width;
        const h = this.height;
        const m = Math.max(0, this.edgePanMarginPx);

        let panX = 0;
        let panY = 0;

        const mx = this.pointerCanvasBackingX;
        const my = this.pointerCanvasBackingY;

        if (mx <= m && w > m * 2) {
            panX = -(m - mx) / Math.max(m, 1);
        } else if (mx >= w - m && w > m * 2) {
            panX = -(w - m - mx) / Math.max(m, 1);
        }

        if (my <= m && h > m * 2) {
            panY = +(m - my) / Math.max(m, 1);
        } else if (my >= h - m && h > m * 2) {
            panY = -(my - (h - m)) / Math.max(m, 1);
        }

        if (Math.abs(panX) > 1e-6 || Math.abs(panY) > 1e-6) {
            const len = Math.hypot(panX, panY);
            if (len > 1e-6) {
                const nx = panX / len;
                const ny = panY / len;
                const s = Math.min(len, 1) * this.edgePanMaxSpeed;
                this.cameraX += nx * s * dtSeconds;
                this.cameraY += ny * s * dtSeconds;
            }
        }
    }

    createShaders() {
        const vertexShaderSource = `#version 300 es
            in vec2 a_position;
            in float a_colorIndex;

            uniform vec2 u_canvas;
            uniform vec2 u_camWorld;
            uniform float u_pixPerWu;
            uniform float u_size;
            uniform vec3 u_colorPalette[6];

            out vec3 v_color;

            void main() {
                float px = u_canvas.x * 0.5 + (a_position.x - u_camWorld.x) * u_pixPerWu;
                float py = u_canvas.y * 0.5 - (a_position.y - u_camWorld.y) * u_pixPerWu;
                float nx = px / u_canvas.x * 2.0 - 1.0;
                float ny = -(py / u_canvas.y * 2.0 - 1.0);
                gl_Position = vec4(nx, ny, 0.0, 1.0);
                // Integer px size so POINTS rasterize as symmetric N×N blocks (fractional sizes distort shapes).
                highp float psz = clamp(round(max(u_size, 1.0)), 1.0, 4096.0);
                gl_PointSize = psz;

                int index = int(a_colorIndex);
                v_color = u_colorPalette[index];
            }
        `;

        const fragmentShaderSource = `#version 300 es
            precision highp float;

            in vec3 v_color;
            out vec4 fragColor;

            void main() {
                vec2 q = abs(gl_PointCoord - vec2(0.5));
                float edge = max(q.x, q.y);
                float mask = step(edge, 0.5);
                float a = mask * 0.8;
                fragColor = vec4(v_color * mask, a);
            }
        `;

        const vertexShader = this.compileShader(this.gl.VERTEX_SHADER, vertexShaderSource);
        const fragmentShader = this.compileShader(this.gl.FRAGMENT_SHADER, fragmentShaderSource);

        this.program = this.createProgram(vertexShader, fragmentShader);

        this.gl.useProgram(this.program);

        this.positionLocation = this.gl.getAttribLocation(this.program, 'a_position');
        this.colorIndexLocation = this.gl.getAttribLocation(this.program, 'a_colorIndex');

        this.canvasLocation = this.gl.getUniformLocation(this.program, 'u_canvas');
        this.camWorldLocation = this.gl.getUniformLocation(this.program, 'u_camWorld');
        this.pixPerWuLocation = this.gl.getUniformLocation(this.program, 'u_pixPerWu');
        this.sizeLocation = this.gl.getUniformLocation(this.program, 'u_size');
        this.colorPaletteLocation = this.gl.getUniformLocation(this.program, 'u_colorPalette');
    }

    createBoundaryResources() {
        const gl = this.gl;

        const vsSrc = `#version 300 es
            in vec2 a_world;
            uniform vec2 u_canvas;
            uniform vec2 u_camWorld;
            uniform float u_pixPerWu;
            void main() {
                float px = u_canvas.x * 0.5 + (a_world.x - u_camWorld.x) * u_pixPerWu;
                float py = u_canvas.y * 0.5 - (a_world.y - u_camWorld.y) * u_pixPerWu;
                float nx = px / u_canvas.x * 2.0 - 1.0;
                float ny = -(py / u_canvas.y * 2.0 - 1.0);
                gl_Position = vec4(nx, ny, 0.0, 1.0);
            }
        `;

        const fsSrc = `#version 300 es
            precision highp float;
            out vec4 fragColor;
            uniform vec4 u_lineColor;
            void main() {
                fragColor = u_lineColor;
            }
        `;

        const vs = this.compileShader(gl.VERTEX_SHADER, vsSrc);
        const fs = this.compileShader(gl.FRAGMENT_SHADER, fsSrc);
        this.boundaryProgram = this.createProgram(vs, fs);

        this.boundaryPositionLoc = gl.getAttribLocation(this.boundaryProgram, 'a_world');
        this.boundaryCanvasLoc = gl.getUniformLocation(this.boundaryProgram, 'u_canvas');
        this.boundaryCamLoc = gl.getUniformLocation(this.boundaryProgram, 'u_camWorld');
        this.boundaryPixLoc = gl.getUniformLocation(this.boundaryProgram, 'u_pixPerWu');
        this.boundaryLineColorLoc = gl.getUniformLocation(this.boundaryProgram, 'u_lineColor');

        this.boundaryBuffer = gl.createBuffer();
        const W = this.worldWidth;
        const H = this.worldHeight;
        this.boundaryWorldVerts = new Float32Array([
            0, 0,
            W, 0,
            W, H,
            0, H,
            0, 0
        ]);

        gl.bindBuffer(gl.ARRAY_BUFFER, this.boundaryBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, this.boundaryWorldVerts, gl.STATIC_DRAW);
    }

    compileShader(type, source) {
        const shader = this.gl.createShader(type);
        this.gl.shaderSource(shader, source);
        this.gl.compileShader(shader);
        
        if (!this.gl.getShaderParameter(shader, this.gl.COMPILE_STATUS)) {
            this.gl.deleteShader(shader);
            return null;
        }
        
        return shader;
    }

    createProgram(vertexShader, fragmentShader) {
        const program = this.gl.createProgram();
        this.gl.attachShader(program, vertexShader);
        this.gl.attachShader(program, fragmentShader);
        this.gl.linkProgram(program);
        
        if (!this.gl.getProgramParameter(program, this.gl.LINK_STATUS)) {
            this.gl.deleteProgram(program);
            return null;
        }
        
        return program;
    }

    createBuffers() {
        // Position buffer
        this.positionBuffer = this.gl.createBuffer();
        
        // Color index buffer (replaces color buffer)
        this.colorIndexBuffer = this.gl.createBuffer();
        
        // Reusable buffer data arrays
        this.positionBufferData = null;
        this.colorIndexBufferData = null;
    }

    createParticles() {
        // Initialize particle data array (lazy allocation)
        // Capacity will grow as needed
        this.particleCount = 0;
        this.particleCapacity = 0;
    }

    createParticle(color, spawnMode = null) {
        // Ensure capacity is allocated before creating particle
        if (!this.particleData || !this.velocityData || !this.colorIndexData) {
            this.ensureParticleCapacity(this.particleCount + 1);
        }

        // Use provided spawn mode or default to current spawn mode
        const mode = spawnMode || this.spawnMode;

        // Small variation in direction for subtle flow
        let angleVariation = (Math.random() - 0.5) * 0.3;
        const speedVariation = 0.7 + Math.random() * 0.3;

        let x, y;
        let baseDirection, baseSpeed;

        if (mode === 'wind') {
            x = 0;
            y = Math.random() * this.worldHeight;
            baseDirection = 0;
            baseSpeed = 1.0 + Math.random() * 0.5;
        } else if (mode === 'rain') {
            x = Math.random() * this.worldWidth;
            y = this.worldHeight;
            baseDirection = -Math.PI / 2;
            baseSpeed = 2.0 + Math.random() * 2.0;
            angleVariation = (Math.random() - 0.5) * 0.1;
        } else {
            x = this.worldWidth * 0.5 + (Math.random() - 0.5) * 400;
            y = 0;
            baseDirection = Math.PI / 2 + (Math.random() - 0.5) * 0.8;
            baseSpeed = 1.5 + Math.random() * 1.0;
        }

        const colorIndex = this.getColorIndex(color);
        const vx = Math.cos(baseDirection + angleVariation) * baseSpeed * speedVariation;
        const vy = Math.sin(baseDirection + angleVariation) * baseSpeed * speedVariation;

        // Add to optimized TypedArrays
        const posIdx = this.particleCount * 2;
        const velIdx = this.particleCount * 2;

        this.particleData[posIdx] = x;
        this.particleData[posIdx + 1] = y;
        // Store velocities as scaled Int16 (-32768 to 32767, scaled by velocityScale)
        this.velocityData[velIdx] = Math.round(vx * this.velocityScale);
        this.velocityData[velIdx + 1] = Math.round(vy * this.velocityScale);
        this.colorIndexData[this.particleCount] = colorIndex;

        // Update cached color count incrementally
        const colorKey = this.colorToKey(color);
        this.cachedColorCounts[colorKey] = (this.cachedColorCounts[colorKey] || 0) + 1;

        this.particleCount++;
    }

    deleteParticles(color, countToDelete) {
        if (countToDelete <= 0 || this.particleCount === 0) {
            return;
        }

        const colorIndex = this.getColorIndex(color);
        const colorKey = this.colorToKey(color);
        let deleted = 0;
        let writeIndex = 0;

        // Use two-pointer technique: read all particles, write only those we want to keep
        // This efficiently compacts the arrays in a single pass
        for (let readIndex = 0; readIndex < this.particleCount; readIndex++) {
            const shouldDelete = this.colorIndexData[readIndex] === colorIndex && deleted < countToDelete;
            
            if (!shouldDelete) {
                // Keep this particle - copy it to the write position
                if (writeIndex !== readIndex) {
                    // Copy position data (2 floats)
                    const readPosIdx = readIndex * 2;
                    const writePosIdx = writeIndex * 2;
                    this.particleData[writePosIdx] = this.particleData[readPosIdx];
                    this.particleData[writePosIdx + 1] = this.particleData[readPosIdx + 1];
                    
                    // Copy velocity data (2 int16s)
                    const readVelIdx = readIndex * 2;
                    const writeVelIdx = writeIndex * 2;
                    this.velocityData[writeVelIdx] = this.velocityData[readVelIdx];
                    this.velocityData[writeVelIdx + 1] = this.velocityData[readVelIdx + 1];
                    
                    // Copy color index (1 byte)
                    this.colorIndexData[writeIndex] = this.colorIndexData[readIndex];
                }
                writeIndex++;
            } else {
                // Delete this particle - skip copying it
                deleted++;
            }
        }

        // Update particle count
        this.particleCount = writeIndex;

        // Update cached color count
        this.cachedColorCounts[colorKey] = Math.max(0, (this.cachedColorCounts[colorKey] || 0) - deleted);
    }

    updateParticles() {
        const now = performance.now();
        const deltaTime = (now - this.lastSpawnTime) / 1000; // Convert to seconds
        this.lastSpawnTime = now;

        // Accumulate spawn time for consistent rate regardless of frame rate
        this.spawnTimeAccumulator = (this.spawnTimeAccumulator || 0) + deltaTime;

        // Calculate how many particles should spawn based on accumulated time
        const particlesToSpawnThisFrame = Math.floor(this.spawnTimeAccumulator * this.spawnRatePerSecond);
        this.spawnTimeAccumulator -= particlesToSpawnThisFrame / this.spawnRatePerSecond; // Keep remainder

        const totalParticlesToSpawn = particlesToSpawnThisFrame;

        // Count colors that need particles
        let activeColors = 0;
        this.availableColors.forEach(colorData => {
            const colorKey = this.colorToKey(colorData.rgb);
            const targetCount = this.colorCounts[colorKey] || 0;
            const currentCount = this.cachedColorCounts[colorKey] || 0;
            if (targetCount > currentCount) {
                activeColors++;
            }
        });

        // Handle spawning if there are active colors
        if (activeColors > 0 && totalParticlesToSpawn > 0) {
            // Build list of active colors that need particles (maintain order from availableColors)
            const activeColorList = [];
            this.availableColors.forEach(colorData => {
                const colorKey = this.colorToKey(colorData.rgb);
                const targetCount = this.colorCounts[colorKey] || 0;
                const currentCount = this.cachedColorCounts[colorKey] || 0;
                if (targetCount > currentCount) {
                    activeColorList.push({
                        colorData: colorData,
                        colorKey: colorKey,
                        needed: targetCount - currentCount
                    });
                }
            });

            // Distribute particles fairly using persistent round-robin across frames
            // This ensures all colors get particles even when spawn rate is low
            // Start from where we left off in the previous frame
            if (activeColorList.length > 0) {
                // Ensure round-robin index is valid for current list
                if (this.roundRobinIndex >= activeColorList.length) {
                    this.roundRobinIndex = 0;
                }
                
                let particlesRemaining = totalParticlesToSpawn;
                let iterations = 0;
                const maxIterations = activeColorList.length * 1000; // Safety limit
                
                while (particlesRemaining > 0 && activeColorList.length > 0 && iterations < maxIterations) {
                    iterations++;
                    
                    // Validate index after potential removals
                    if (this.roundRobinIndex >= activeColorList.length) {
                        this.roundRobinIndex = 0;
                    }
                    
                    // Get current color from round-robin index
                    const activeColor = activeColorList[this.roundRobinIndex];
                    
                    if (activeColor && activeColor.needed > 0) {
                        // Spawn 1 particle for this color
                        this.ensureParticleCapacity(this.particleCount + 1);
                        this.createParticle(activeColor.colorData.rgb);
                        
                        activeColor.needed--;
                        particlesRemaining--;
                        
                        // Remove color if it reached its target
                        if (activeColor.needed === 0) {
                            activeColorList.splice(this.roundRobinIndex, 1);
                            // After removal, adjust index if necessary
                            if (activeColorList.length === 0) {
                                this.roundRobinIndex = 0;
                                break;
                            }
                            // If we removed the last element, wrap to beginning
                            if (this.roundRobinIndex >= activeColorList.length) {
                                this.roundRobinIndex = 0;
                            }
                            // Continue with current index (which now points to next color after removal)
                            continue;
                        }
                    }
                    
                    // Move to next color in round-robin
                    this.roundRobinIndex = (this.roundRobinIndex + 1) % activeColorList.length;
                }
            } else {
                // No active colors, reset round-robin index
                this.roundRobinIndex = 0;
            }
        } else if (activeColors === 0) {
            // No active colors, reset round-robin index
            this.roundRobinIndex = 0;
        }

        // Update particle positions (optimized for high particle counts)
        // Using separated arrays: positions (Float32) and velocities (Int16 scaled)
        const particleData = this.particleData;
        const velocityData = this.velocityData;
        const width = this.worldWidth;
        const height = this.worldHeight;
        const count = this.particleCount;
        const velScaleInv = this.velocityScaleInv; // Use cached inverse for faster multiplication
        const speedMul = this.particleSpeedMul;

        // Optimized loop - convert Int16 velocities to floats on-the-fly
        // Cache velocity scale division for better performance
        for (let i = 0; i < count; i++) {
            const posIdx = i * 2;
            const velIdx = i * 2;

            // Convert scaled Int16 velocities back to floats (use multiplication for speed)
            const vx = velocityData[velIdx] * velScaleInv * speedMul;
            const vy = velocityData[velIdx + 1] * velScaleInv * speedMul;

            // Update position
            let x = particleData[posIdx] + vx;
            let y = particleData[posIdx + 1] + vy;

            let vi = velocityData[velIdx];
            let vj = velocityData[velIdx + 1];

            if (this.boundaryMode === 'toroidal') {
                if (x < 0) {
                    x += width;
                } else if (x >= width) {
                    x -= width;
                }

                if (y < 0) {
                    y += height;
                } else if (y >= height) {
                    y -= height;
                }
            } else {
                const eps = 1e-5;
                if (x <= eps) {
                    x = eps;
                    vi = Math.max(-32768, Math.min(32767, -vi));
                } else if (x >= width - eps) {
                    x = Math.max(eps, width - eps);
                    vi = Math.max(-32768, Math.min(32767, -vi));
                }
                if (y <= eps) {
                    y = eps;
                    vj = Math.max(-32768, Math.min(32767, -vj));
                } else if (y >= height - eps) {
                    y = Math.max(eps, height - eps);
                    vj = Math.max(-32768, Math.min(32767, -vj));
                }
            }

            velocityData[velIdx] = vi;
            velocityData[velIdx + 1] = vj;
            particleData[posIdx] = x;
            particleData[posIdx + 1] = y;
        }
        
        // Track particle speed using real-world clock time (for lag detection)
        // Increment frame counter for speed tracking
        if (this.particleCount > 0 && !this.isPaused) {
            this.frameCountForSpeedTracking++;
        }
        
        if (this.particleCount > 0 && !this.isPaused) {
            const now = performance.now();
            const realTimeDelta = (now - this.lastRealTimeCheck) / 1000; // Real time in seconds
            
            // Check every 100ms for accuracy
            if (realTimeDelta >= 0.1) {
                // Use first particle as reference (or random one if available)
                const refIdx = this.referenceParticleIndex % this.particleCount;
                const posIdx = refIdx * 2;
                const velIdx = refIdx * 2;
                
                const currentX = this.particleData[posIdx];
                const currentY = this.particleData[posIdx + 1];
                // Convert scaled Int16 velocities back to floats (use multiplication for speed)
                const vx = this.velocityData[velIdx] * this.velocityScaleInv * this.particleSpeedMul;
                const vy = this.velocityData[velIdx + 1] * this.velocityScaleInv * this.particleSpeedMul;
                
                // Calculate velocity magnitude (pixels per frame)
                const velocityMagnitude = Math.sqrt(vx * vx + vy * vy);
                
                // Initialize tracking if this is the first check
                if (this.referenceParticleLastX === 0 && this.referenceParticleLastY === 0) {
                    this.referenceParticleLastX = currentX;
                    this.referenceParticleLastY = currentY;
                    this.lastRealTimeCheck = now;
                    this.frameCountForSpeedTracking = 0;
                    return; // Skip calculation this frame, wait for next check
                }
                
                if (velocityMagnitude > 0 && this.frameCountForSpeedTracking > 0) {
                    // Calculate actual distance traveled
                    let distanceX = currentX - this.referenceParticleLastX;
                    let distanceY = currentY - this.referenceParticleLastY;
                    
                    // Handle wrapping (particle might have wrapped around screen)
                    if (Math.abs(distanceX) > this.worldWidth / 2) {
                        distanceX = distanceX > 0 ? distanceX - this.worldWidth : distanceX + this.worldWidth;
                    }
                    if (Math.abs(distanceY) > this.worldHeight / 2) {
                        distanceY = distanceY > 0 ? distanceY - this.worldHeight : distanceY + this.worldHeight;
                    }
                    
                    const actualDistance = Math.sqrt(distanceX * distanceX + distanceY * distanceY);
                    
                    // Calculate expected distance based on real-world time
                    // Expected: How far particle SHOULD move in real time if running at target FPS
                    // Velocity is pixels per frame, so we convert to pixels per second
                    // Use your target FPS (240) as the baseline expectation
                    const targetFPS = 240; // Your target/expected FPS
                    const expectedDistancePerSecond = velocityMagnitude * targetFPS;
                    const expectedDistance = expectedDistancePerSecond * realTimeDelta;
                    
                    // Calculate simulation speed (actual / expected)
                    // 100% = particles moving at expected speed (240 FPS)
                    // <100% = particles moving slower in real time (lagging - FPS dropped below 240)
                    // >100% = particles moving faster (FPS above 240)
                    if (expectedDistance > 0) {
                        this.simulationSpeed = actualDistance / expectedDistance;
                        // Clamp to reasonable range (0-2.0)
                        this.simulationSpeed = Math.max(0, Math.min(2.0, this.simulationSpeed));
                    }
                }
                
                // Store current position and velocity for next check
                this.referenceParticleLastX = currentX;
                this.referenceParticleLastY = currentY;
                this.referenceParticleVelocity = velocityMagnitude;
                this.lastRealTimeCheck = now;
                this.frameCountForSpeedTracking = 0; // Reset frame counter
            }
        } else if (this.particleCount === 0) {
            // Reset tracking when no particles
            this.referenceParticleLastX = 0;
            this.referenceParticleLastY = 0;
            this.simulationSpeed = 1.0;
            this.frameCountForSpeedTracking = 0;
        }
    }

    render() {
        const wallNow = performance.now();
        const dtWall = Math.min((wallNow - this.prevRenderWallClock) / 1000, 0.12);
        this.prevRenderWallClock = wallNow;
        this.updateCamera(dtWall);

        if (!this.isPaused) {
            this.updateParticles();
        }
        
        // Update performance displays
        const particleCountDisplay = document.getElementById('particleCountDisplay');
        const fpsDisplay = document.getElementById('fpsDisplay');
        const memoryDisplay = document.getElementById('memoryDisplay');
        
        // Calculate FPS (only when not paused)
        if (!this.isPaused) {
            this.frameCount++;
        }
        const now = performance.now();
        const deltaTime = now - this.lastFpsUpdate;
        
        if (deltaTime >= 1000) { // Update every second
            if (!this.isPaused) {
                this.fps = Math.round((this.frameCount * 1000) / deltaTime);
            }
            this.frameCount = 0;
            this.lastFpsUpdate = now;
        }
        
        // Update displays
        if (particleCountDisplay) {
            particleCountDisplay.textContent = this.particleCount.toLocaleString();
        }
        
        if (fpsDisplay) {
            fpsDisplay.textContent = this.isPaused ? 'Paused' : (this.fps || 0).toString();
        }
        
        if (memoryDisplay) {
            const memoryUsage = this.calculateMemoryUsage();
            const particleMemoryMB = (memoryUsage.total.used / 1048576).toFixed(2);
            let browserMemory = 'N/A';
            if (performance.memory) {
                const heapUsedMB = (performance.memory.usedJSHeapSize / 1048576).toFixed(2);
                browserMemory = `${heapUsedMB} MB`;
            }
            memoryDisplay.textContent = `${particleMemoryMB} MB | ${browserMemory}`;
        }
        
        // Update current count displays (left side) to show actual particle counts
        this.availableColors.forEach((colorData, index) => {
            const colorKey = this.colorToKey(colorData.rgb);
            const currentCountDisplay = document.getElementById(`colorCurrentCount-${index}`);
            if (currentCountDisplay) {
                const actualCount = this.cachedColorCounts[colorKey] || 0;
                currentCountDisplay.textContent = actualCount.toLocaleString();
            }
        });
        
        const gl = this.gl;
        const ppw = this.getEffectivePixelsPerWorld();

        /** Sum of viewport-clipped sprite areas ÷ canvas pixels × 100 (overlap counted). Matches shader psz rounding. */
        let occupancyPercent = 0;

        gl.clearColor(0.04, 0.04, 0.04, 1.0);
        gl.clear(gl.COLOR_BUFFER_BIT);

        if (this.boundaryProgram && this.boundaryBuffer) {
            gl.useProgram(this.boundaryProgram);
            gl.uniform2f(this.boundaryCanvasLoc, this.width, this.height);
            gl.uniform2f(this.boundaryCamLoc, this.cameraX, this.cameraY);
            gl.uniform1f(this.boundaryPixLoc, ppw);
            gl.uniform4f(this.boundaryLineColorLoc, 0.38, 0.42, 0.46, 0.9);

            gl.bindBuffer(gl.ARRAY_BUFFER, this.boundaryBuffer);
            gl.vertexAttribPointer(this.boundaryPositionLoc, 2, gl.FLOAT, false, 0, 0);
            gl.enableVertexAttribArray(this.boundaryPositionLoc);
            gl.disableVertexAttribArray(this.colorIndexLocation);
            gl.drawArrays(gl.LINE_STRIP, 0, 5);
        }

        const currentCount = this.particleCount;

        if (
            currentCount > 0 &&
            this.particleData &&
            this.velocityData &&
            this.colorIndexData
        ) {
        
        // Reuse buffers - only resize if needed
        if (!this.positionBufferData || this.positionBufferData.length < currentCount * 2) {
            this.positionBufferData = new Float32Array(currentCount * 2);
            this.colorIndexBufferData = new Float32Array(currentCount);
        }
        
        // Extract data from optimized TypedArrays into separate buffers
        // Cache references for faster access
        const particleData = this.particleData; // Positions: 2 floats per particle
        const colorIndexData = this.colorIndexData; // Color indices: 1 byte per particle (Uint8Array)
        const positionBufferData = this.positionBufferData;
        const colorIndexBufferData = this.colorIndexBufferData;

        const cwOcc = this.width;
        const chOcc = this.height;
        const denomOcc = cwOcc * chOcc;
        const pszOcc = Math.min(
            4096,
            Math.max(1, Math.round(Math.max(this.particlePixelSize, 1)))
        );
        const halfOcc = pszOcc * 0.5;
        const cwHalfOcc = cwOcc * 0.5;
        const chHalfOcc = chOcc * 0.5;
        const camXOcc = this.cameraX;
        const camYOcc = this.cameraY;
        let occupancyAreaSum = 0;

        // Optimized loop - copy positions and color indices directly
        for (let i = 0; i < currentCount; i++) {
            const posIdx = i * 2;

            const wx = particleData[posIdx];
            const wy = particleData[posIdx + 1];

            // Position (direct copy - already in correct format)
            positionBufferData[posIdx] = wx;
            positionBufferData[posIdx + 1] = wy;

            const bx = cwHalfOcc + (wx - camXOcc) * ppw;
            const by = chHalfOcc - (wy - camYOcc) * ppw;
            const ax1 = bx - halfOcc;
            const ax2 = bx + halfOcc;
            const ay1 = by - halfOcc;
            const ay2 = by + halfOcc;
            const wVis = Math.min(ax2, cwOcc) - Math.max(ax1, 0);
            const hVis = Math.min(ay2, chOcc) - Math.max(ay1, 0);
            if (wVis > 0 && hVis > 0) {
                occupancyAreaSum += wVis * hVis;
            }

            // Color index (convert Uint8 to float for attribute)
            colorIndexBufferData[i] = colorIndexData[i];
        }

        occupancyPercent =
            denomOcc > 0 ? (occupancyAreaSum / denomOcc) * 100 : 0;

        gl.useProgram(this.program);

        // Position buffer
        gl.bindBuffer(gl.ARRAY_BUFFER, this.positionBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, positionBufferData.subarray(0, currentCount * 2), gl.STREAM_DRAW);
        gl.enableVertexAttribArray(this.positionLocation);
        gl.vertexAttribPointer(this.positionLocation, 2, gl.FLOAT, false, 0, 0);
        
        // Color index buffer (replaces color buffer)
        gl.bindBuffer(gl.ARRAY_BUFFER, this.colorIndexBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, colorIndexBufferData.subarray(0, currentCount), gl.STREAM_DRAW);
        gl.enableVertexAttribArray(this.colorIndexLocation);
        gl.vertexAttribPointer(this.colorIndexLocation, 1, gl.FLOAT, false, 0, 0);
        
        // Set uniforms
        gl.uniform2f(this.canvasLocation, this.width, this.height);
        gl.uniform2f(this.camWorldLocation, this.cameraX, this.cameraY);
        gl.uniform1f(this.pixPerWuLocation, ppw);
        gl.uniform1f(this.sizeLocation, this.particlePixelSize);
        
        // Upload color palette as uniform array (cached, only needs to be uploaded once per frame)
        gl.uniform3fv(this.colorPaletteLocation, this.colorPaletteArray);
        
        // Draw particles
        gl.drawArrays(gl.POINTS, 0, currentCount);
        }

        const occupancyPercentDisplay =
            document.getElementById('occupancyPercentDisplay');
        if (occupancyPercentDisplay) {
            occupancyPercentDisplay.textContent = `${Math.round(occupancyPercent)}%`;
        }

        this.syncBoundaryEdgeHandlesOverlay();

        this.updateParticleSelectionHud();
    }

    animate() {
        this.render();
        this.animationFrameId = requestAnimationFrame(() => this.animate());
    }
    
    setupControls() {
        const pauseButton = document.getElementById('pauseButton');
        const restartButton = document.getElementById('restartButton');
        const fountainButton = document.getElementById('fountainButton');
        
        if (pauseButton) {
            pauseButton.addEventListener('click', () => {
                this.togglePause();
            });
        }
        
        if (restartButton) {
            restartButton.addEventListener('click', () => {
                this.restart();
            });
        }
        
        if (fountainButton) {
            // Initialize button text based on current spawn mode
            this.updateFountainButton();
            
            fountainButton.addEventListener('click', () => {
                // Cycle through: fountain → wind → rain → fountain
                if (this.spawnMode === 'fountain') {
                    this.spawnMode = 'wind';
                } else if (this.spawnMode === 'wind') {
                    this.spawnMode = 'rain';
                } else {
                    this.spawnMode = 'fountain';
                }
                this.updateFountainButton();
            });
        }

        const boundaryToroidalBtn = document.getElementById('boundaryModeToroidal');
        const boundaryReflectBtn = document.getElementById('boundaryModeReflect');
        const syncBoundaryModeButtons = () => {
            const tor = this.boundaryMode === 'toroidal';
            boundaryToroidalBtn?.classList.toggle('active', tor);
            boundaryReflectBtn?.classList.toggle('active', !tor);
        };
        if (boundaryToroidalBtn) {
            boundaryToroidalBtn.addEventListener('click', () => {
                this.boundaryMode = 'toroidal';
                syncBoundaryModeButtons();
                this.clampParticlesToBounds();
            });
        }
        if (boundaryReflectBtn) {
            boundaryReflectBtn.addEventListener('click', () => {
                this.boundaryMode = 'reflect';
                syncBoundaryModeButtons();
                this.clampParticlesToBounds();
            });
        }
        syncBoundaryModeButtons();
    }

    setupCameraInput() {
        const canvas = this.canvas;

        canvas.addEventListener(
            'wheel',
            ev => {
                if (ev.deltaY === 0) {
                    return;
                }
                ev.preventDefault();
                const factor = Math.exp(-ev.deltaY * this.zoomWheelSensitivity);
                if (!Number.isFinite(factor) || factor === 1) {
                    return;
                }
                const { bx, by } = this.backingPixelFromClientEvent(ev);
                this.zoomTowardBackingPixel(bx, by, factor);
            },
            { passive: false }
        );

        const endMiddlePan = ev => {
            if (!this.middlePanDragging || ev.pointerId !== this.middlePanPointerId) {
                return;
            }
            try {
                canvas.releasePointerCapture(ev.pointerId);
            } catch (_) {
                /* noop */
            }
            this.middlePanDragging = false;
            this.middlePanPointerId = null;
        };

        canvas.addEventListener('pointerdown', ev => {
            if (ev.button !== 1) {
                return;
            }
            ev.preventDefault();
            this.middlePanDragging = true;
            this.middlePanPointerId = ev.pointerId;
            const { bx, by } = this.backingPixelFromClientEvent(ev);
            this.middlePanLastBX = bx;
            this.middlePanLastBY = by;
            try {
                canvas.setPointerCapture(ev.pointerId);
            } catch (_) {
                /* noop */
            }
        });

        canvas.addEventListener('pointerup', ev => {
            if (ev.button !== 1) {
                return;
            }
            endMiddlePan(ev);
        });

        canvas.addEventListener('pointercancel', ev => endMiddlePan(ev));

        canvas.addEventListener('lostpointercapture', ev => {
            if (ev.pointerId === this.middlePanPointerId) {
                this.middlePanDragging = false;
                this.middlePanPointerId = null;
            }
        });

        canvas.addEventListener('pointermove', ev => {
            const { bx, by } = this.backingPixelFromClientEvent(ev);
            this.pointerCanvasBackingX = bx;
            this.pointerCanvasBackingY = by;
            this.pointerOverCanvas = true;

            if (this.marqueeSelecting && ev.pointerId === this.marqueePointerId) {
                this.marqueeCurrentBX = bx;
                this.marqueeCurrentBY = by;
            }

            if (this.middlePanDragging && ev.pointerId === this.middlePanPointerId) {
                const ppw = this.getEffectivePixelsPerWorld();
                if (ppw > 0) {
                    const dx = bx - this.middlePanLastBX;
                    const dy = by - this.middlePanLastBY;
                    this.cameraX -= dx / ppw;
                    this.cameraY += dy / ppw;
                }
                this.middlePanLastBX = bx;
                this.middlePanLastBY = by;
            }
        });

        canvas.addEventListener('pointerenter', ev => {
            const { bx, by } = this.backingPixelFromClientEvent(ev);
            this.pointerCanvasBackingX = bx;
            this.pointerCanvasBackingY = by;
            this.pointerOverCanvas = true;
        });

        canvas.addEventListener('pointerleave', () => {
            if (
                !this.middlePanDragging &&
                !this.marqueeSelecting &&
                !this.boundaryEdgeDragging
            ) {
                this.pointerOverCanvas = false;
            }
        });

        canvas.addEventListener('contextmenu', ev => ev.preventDefault());

        canvas.addEventListener('auxclick', ev => {
            if (ev.button === 1) {
                ev.preventDefault();
            }
        });
    }

    setupSettingsOverlay() {
        const overlay = document.getElementById('settingsOverlay');
        const closeBtn = document.getElementById('closeSettingsButton');
        const fitBtn = document.getElementById('fitWorldButton');

        const sliderMargin = document.getElementById('sliderEdgePanMargin');
        const sliderSpeed = document.getElementById('sliderEdgePanSpeed');
        const sliderSens = document.getElementById('sliderZoomSensitivity');
        const sliderMin = document.getElementById('sliderZoomMin');
        const sliderMax = document.getElementById('sliderZoomMax');

        const syncLabels = () => {
            document.getElementById('valEdgePanMargin').textContent = `${this.edgePanMarginPx}`;
            document.getElementById('valEdgePanSpeed').textContent = `${this.edgePanMaxSpeed}`;
            document.getElementById('valZoomSensitivity').textContent = this.zoomWheelSensitivity.toFixed(4);
            document.getElementById('valZoomMin').textContent = this.zoomMinRel.toFixed(2);
            document.getElementById('valZoomMax').textContent = `${this.zoomMaxRel}`;
        };

        if (sliderMargin) {
            sliderMargin.value = `${this.edgePanMarginPx}`;
            sliderMargin.addEventListener('input', () => {
                this.edgePanMarginPx = Number(sliderMargin.value);
                syncLabels();
            });
        }

        if (sliderSpeed) {
            sliderSpeed.value = `${this.edgePanMaxSpeed}`;
            sliderSpeed.addEventListener('input', () => {
                this.edgePanMaxSpeed = Number(sliderSpeed.value);
                syncLabels();
            });
        }

        if (sliderSens) {
            sliderSens.value = `${this.zoomWheelSensitivity}`;
            sliderSens.addEventListener('input', () => {
                this.zoomWheelSensitivity = Number(sliderSens.value);
                syncLabels();
            });
        }

        if (sliderMin) {
            sliderMin.value = `${this.zoomMinRel}`;
            sliderMin.addEventListener('input', () => {
                this.zoomMinRel = Number(sliderMin.value);
                if (sliderMax && this.zoomMinRel >= Number(sliderMax.value)) {
                    this.zoomMinRel = Number(sliderMax.value) - 0.05;
                    sliderMin.value = `${this.zoomMinRel}`;
                }
                this.clampZoomMultiplier();
                syncLabels();
            });
        }

        if (sliderMax) {
            sliderMax.value = `${this.zoomMaxRel}`;
            sliderMax.addEventListener('input', () => {
                this.zoomMaxRel = Number(sliderMax.value);
                if (sliderMin && this.zoomMaxRel <= Number(sliderMin.value)) {
                    this.zoomMaxRel = Number(sliderMin.value) + 1;
                    sliderMax.value = `${this.zoomMaxRel}`;
                }
                this.clampZoomMultiplier();
                syncLabels();
            });
        }

        const setOpen = open => {
            this.settingsOpen = open;
            if (!overlay) {
                return;
            }
            if (open) {
                overlay.classList.add('is-visible');
                overlay.setAttribute('aria-hidden', 'false');
            } else {
                overlay.classList.remove('is-visible');
                overlay.setAttribute('aria-hidden', 'true');
            }
            this.prevRenderWallClock = performance.now();
        };

        if (closeBtn) {
            closeBtn.addEventListener('click', () => setOpen(false));
        }

        if (fitBtn) {
            fitBtn.addEventListener('click', () => {
                this.resetCameraFitWorld();
                syncLabels();
            });
        }

        if (overlay) {
            overlay.addEventListener('click', ev => {
                if (ev.target === overlay) {
                    setOpen(false);
                }
            });
        }

        window.addEventListener('keydown', ev => {
            if (ev.key !== 'Escape' || !overlay) {
                return;
            }
            ev.preventDefault();
            if (overlay.classList.contains('is-visible')) {
                setOpen(false);
            } else {
                setOpen(true);
            }
        });

        syncLabels();
    }

    updateFountainButton() {
        const fountainButton = document.getElementById('fountainButton');
        if (fountainButton) {
            // Display current mode name
            const modeNames = {
                'fountain': 'Fountain',
                'wind': 'Wind',
                'rain': 'Rain'
            };
            fountainButton.textContent = modeNames[this.spawnMode] || 'Fountain';
        }
    }
    
    togglePause() {
        this.isPaused = !this.isPaused;
        const pauseButton = document.getElementById('pauseButton');
        
        if (this.isPaused) {
            if (pauseButton) {
                pauseButton.textContent = 'Resume';
                pauseButton.classList.add('paused');
            }
        } else {
            if (pauseButton) {
                pauseButton.textContent = 'Pause';
                pauseButton.classList.remove('paused');
            }
            // Reset spawn time to avoid huge delta when resuming
            this.lastSpawnTime = performance.now();
            this.prevRenderWallClock = performance.now();
            // Resume animation if paused
            if (!this.animationFrameId) {
                this.animate();
            }
        }
    }
    
    restart() {
        // Clear all particles
        this.particleCount = 0;
        this.particlesToSpawn = 0;

        // Reset all color counts
        Object.keys(this.colorCounts).forEach(key => {
            this.colorCounts[key] = 0;
            this.cachedColorCounts[key] = 0;
        });

        // Reset spawn timing accumulator and round-robin index
        this.spawnTimeAccumulator = 0;
        this.roundRobinIndex = 0;

        // Reset all color sliders
        this.availableColors.forEach((colorData, index) => {
            const colorSlider = document.getElementById(`colorSlider-${index}`);
            const currentCountDisplay = document.getElementById(`colorCurrentCount-${index}`);
            const targetCountDisplay = document.getElementById(`colorTargetCount-${index}`);
            if (colorSlider) {
                colorSlider.value = 0;
            }
            if (currentCountDisplay) {
                currentCountDisplay.textContent = '0';
            }
            if (targetCountDisplay) {
                targetCountDisplay.textContent = '0';
            }
        });

        // Reset spawn rate toggle button (default to 1K)
        this.currentSpawnRateIndex = 0;
        this.spawnRatePerSecond = 1000;
        this.updateSpawnRateButton();
        
        // Reset spawn mode to fountain
        this.spawnMode = 'fountain';
        this.updateFountainButton();

        this.resetCameraFitWorld();

        this.clearParticleSelection();

        if (this.isPaused) {
            this.togglePause();
        }
    }
    
    /**
     * Get detailed performance metrics for analytics
     * Returns object with FPS, memory, particle stats, etc.
     * Useful for performance monitoring and debugging
     * 
     * Usage: const metrics = particleSystem.getPerformanceMetrics();
     *        console.log(metrics); // See detailed breakdown
     */
    getPerformanceMetrics() {
        const memoryUsage = this.calculateMemoryUsage();
        
        const metrics = {
            fps: this.fps,
            particleCount: this.particleCount,
            particleCapacity: this.particleCapacity,
            spawnRate: this.spawnRatePerSecond,
            isPaused: this.isPaused,
            memory: {
                particles: {
                    used: {
                        bytes: memoryUsage.total.used,
                        mb: memoryUsage.total.used / 1048576,
                        formatted: (memoryUsage.total.used / 1048576).toFixed(2) + ' MB'
                    },
                    allocated: {
                        bytes: memoryUsage.total.allocated,
                        mb: memoryUsage.total.allocated / 1048576,
                        formatted: (memoryUsage.total.allocated / 1048576).toFixed(2) + ' MB'
                    },
                    bytesPerParticle: memoryUsage.total.bytesPerParticle,
                    breakdown: {
                        particleStorage: {
                            used: memoryUsage.particleStorage.used,
                            allocated: memoryUsage.particleStorage.allocated,
                            overhead: memoryUsage.particleStorage.overhead,
                            overheadPercent: memoryUsage.particleStorage.allocated > 0 
                                ? ((memoryUsage.particleStorage.overhead / memoryUsage.particleStorage.allocated) * 100).toFixed(1) + '%'
                                : '0%'
                        },
                        renderingBuffers: {
                            allocated: memoryUsage.renderingBuffers.allocated
                        }
                    }
                },
                browser: null
            },
            colorCounts: { ...this.colorCounts }
        };
        
        // Add browser memory if available (Chrome's performance.memory API)
        if (performance.memory) {
            metrics.memory.browser = {
                used: {
                    bytes: performance.memory.usedJSHeapSize,
                    mb: performance.memory.usedJSHeapSize / 1048576,
                    formatted: (performance.memory.usedJSHeapSize / 1048576).toFixed(2) + ' MB'
                },
                total: {
                    bytes: performance.memory.totalJSHeapSize,
                    mb: performance.memory.totalJSHeapSize / 1048576,
                    formatted: (performance.memory.totalJSHeapSize / 1048576).toFixed(2) + ' MB'
                },
                limit: {
                    bytes: performance.memory.jsHeapSizeLimit,
                    mb: performance.memory.jsHeapSizeLimit / 1048576,
                    formatted: (performance.memory.jsHeapSizeLimit / 1048576).toFixed(0) + ' MB'
                },
                // Calculate what percentage of browser heap is used by particles
                particlePercentage: performance.memory.usedJSHeapSize > 0 
                    ? ((memoryUsage.total.used / performance.memory.usedJSHeapSize) * 100).toFixed(2) + '%'
                    : '0%'
            };
        }
        
        return metrics;
    }
}

// Initialize particle system when page loads
window.addEventListener('load', () => {
    try {
        const canvas = document.getElementById('particleCanvas');
        if (!canvas) {
            return;
        }
        window.particleSystem = new ParticleSystem(canvas);
        
        // Expose metrics access for debugging/analytics
        // Usage: particleSystem.getPerformanceMetrics() in console
    } catch (error) {
        // Display user-friendly error message
        const errorDiv = document.createElement('div');
        errorDiv.style.cssText = 'position: fixed; top: 50%; left: 50%; transform: translate(-50%, -50%); background: rgba(255, 0, 0, 0.1); color: #ff6b6b; padding: 20px; border-radius: 8px; border: 1px solid #ff6b6b; z-index: 1000; font-family: monospace;';
        errorDiv.textContent = 'Failed to initialize particle system. Please check browser console for details.';
        document.body.appendChild(errorDiv);
    }
});
